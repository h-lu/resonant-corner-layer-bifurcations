module
public import Resonant.BlockSpeed.Motion

@[expose] public noncomputable section
namespace Corner.BlockSpeed
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 450000
open Physical Nonlinear Folds Reduce Cluster
variable {N k n m : ℕ} {B : Base N} {x y : E N} {f g φ ψ : Field N}
    {u v w p q z : X B} {U : Family N} {a b h t μ ν r s ε : ℝ}
    {c : Line} {I J : Set ℝ} {ξ η : E k}
variable {β : Weight B}
variable {A : Cluster.Spectrum β U h} {T : Frame B k} 
variable {Z : Frame B k} {M : MatrixR k} {W : E k → X B}
variable {y₁ y₂ b₁ : XC B} {ζ ζ' : ComplexAmp k} {K : Op B}
variable  {e : Fin k → Field N} {φ₁ : E N → ℂ}
    {C : ClusterChart N k} {F : ComplexGraph N k}
variable {A₀ : ChartData B k} {L L₀ : ℝ}

open Away Isolate
variable {ι : Type} {R : Regime ι} {Λ δ τ : ι → ℝ}
    {V W₀ Q : ι → X B} {T₀ : ι → Frame B k} {D₀ : ι → MatrixR k}
    {P₁ : ι → Cluster.System B k} {ξ₀ : ι → E k} {A₁ : ι → ChartData B k} {S₀ : ι → Set ℝ}
    {Y Y' : Type} [NormedAddCommGroup Y] [NormedAddCommGroup Y'] {f₁ f₂ f₃ f₄ : ι → Y}
open Mixed Crossing
open RankOne (boxes boxes_fst boxes_small boxes_iff boxed narrow narrow_iff narrowed narrow_var
  shrink_fst inv_power)
open LogBounds (ref)
variable {F₀ : ι → Frame B k} {M₀ : ι → MatrixR k} {l : ι → Cluster.Levels k}
  {d : ℝ}

open CenterMotion
variable {M' : ℕ} {θ H T' J' L' P A' : ℝ}
    {ν₀ : Normal} {Y₀ : Cylinder} {L₁ : Corner.Levels} {ψ : Traveling}
    {P₃ : Feet N 1} {e₁ : ι → Fin k → Packet 1} {n₁ m₁ : ι → ℕ}
open LayerMatch
variable {tor : Bool} {o j l' : ℕ} {J₀ : E k →L[ℝ] E k}
    {E₀ : E k → ℝ} {F : E k → E k} {B₁ B₂ : ι → ℝ}
open RayEnergy
variable {Φ Φ' : E k → ℝ} {F' : E k → E k}
variable {G : Source ν₀ Y₀ L₁ ψ β U P₃}
open CenterRank
open LevelDrift ReverseTransfer
variable {σ : Bool}
open EndGraph SpatialJet
variable {F₁ : ι → ℝ → Frame B k} {M₁ : ι → ℝ → MatrixR k}
    {Z₁ : ι → E k → E k} {p' : ℝ}
open JetEnergy
variable {P₀ : Cluster.System B k}

lemma along (H : RayEnergy.RealPath P₀ r ξ) :
    (fun t : ℝ => P₀.GR r (t • ξ) - P₀.block (t • ξ)) =ᶠ[𝓝 0]
      (fun t => P₀.reader (forcing P₀ r ξ t)) := by
  filter_upwards [H] with t ht
  rw [ht.output,add_sub_cancel_left]
  rfl

lemma value (H : RayEnergy.RealPath P₀ r ξ) :
    P₀.GR r 0 = P₀.reader (sourceJet P₀ r ξ 0) := by
  simpa only [zero_smul,map_zero,sub_zero,sourceJet,iteratedDeriv_zero]
    using (along H).eq_of_nhds

lemma differential (H : RayEnergy.RealPath P₀ r ξ) :
    (fderiv ℝ (P₀.GR r) 0 - P₀.block) ξ = P₀.reader (sourceJet P₀ r ξ 1) := by
  have hd := H.self_of_nhds.out
  have hx : HasDerivAt (fun t : ℝ => t • ξ) ξ 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).smul_const ξ
  have h₁ := (hd.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 hx
  have h₂ := P₀.block.hasFDerivAt.comp_hasDerivAt 0 hx
  have he := (along H).iteratedDeriv_eq 1
  rw [through _ H.smooth] at he
  erw [iteratedDeriv_one,(h₁.sub h₂).deriv] at he
  simpa only [zero_smul] using! he

lemma real_path (J : Local R τ A₁ L) (ξ₀ : ι → E k) :
    ∀ᶠ i in R.l, RayEnergy.RealPath ((A₁ i).sys (τ i)) (A₁ i).scale (ξ₀ i) := by
  filter_upwards [J.wave,R.pos] with i hi hp
  have hh : ContinuousAt (fun t : ℝ => t • ξ₀ i) 0 := continuousAt_id.smul continuousAt_const
  exact (hh.norm.eventually (gt_mem_nhds (by simpa using Real.rpow_pos_of_pos hp L :
    ‖(0:ℝ) • ξ₀ i‖ < R.h i ^ L))).mono fun _ ht => (hi _ ht.le).1

lemma bounds (J : Local R τ A₁ L) (hx : Cost R false ξ₀) :
    JetEnergy.Bounds R (fun i => (A₁ i).sys (τ i)) (fun i => (A₁ i).scale) ξ₀ := by
  refine ⟨real_path J ξ₀,?_,apply_right J.frame hx,J.inv,J.error⟩
  have hh := (apply_right J.frame (Cost.zero R true)).sub (apply_right J.inv J.error)
  simp only [RayEnergy.waveJet,iteratedDeriv_zero,RayEnergy.path,zero_smul]
  exact Cost.of_le (Rate.prod (Rate.const R two_pos.le) hh (Eventually.of_forall fun _ =>
    norm_nonneg _)) ((J.wave.and R.pos).mono fun i h => wave_bound
      (h.1 0 (by rw [norm_zero]; exact Real.rpow_nonneg h.2.le _)).1)

end Corner.BlockSpeed
