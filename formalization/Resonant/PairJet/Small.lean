module
public import Resonant.PairJet.Flat

@[expose] public noncomputable section
namespace Corner.PairJet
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
variable {A₀ : ChartData B 4} {L L₀ : ℝ}

open Away Isolate
variable {ι : Type} {R : Regime ι} {Λ δ τ : ι → ℝ}
    {V W₀ Q : ι → X B} {T₀ : ι → Frame B k} {D₀ : ι → MatrixR k}
    {P₁ : ι → Cluster.System B k} {ξ₀ : ι → E k} {A₁ : ι → ChartData B 4} {S₀ : ι → Set ℝ}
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
    {P₃ : Feet N 1} {e₁ : ι → Fin 4 → Packet 1} {n₁ m₁ : ι → ℕ}
open LayerMatch
variable {tor : Bool} {o j l' : ℕ} {J₀ : E k →L[ℝ] E k}
    {E₀ : E k → ℝ} {F : E k → E k} {B₁ B₂ : ι → ℝ}
open RayEnergy
variable {Φ Φ' : E k → ℝ} {F' : E k → E k}
variable {G : Source ν₀ Y₀ L₁ ψ β U P₃}
open CenterRank
variable {B₃ B₄ c₀ : ℝ} {D₃ : PairAxes.Two} {D₄ : ι → PairAxes.Two}
    {V₀ : ι → E 4 → E 4} {e₃ : Fin 4 → Packet 1}
open SpatialJet

lemma cubic (D : EndGraph.Graph R ν₀ Y₀ β U P₃ L P A₁ e₁)
    (h : Flat R A₁ (field D₄ B₁ B₂)) (K : ℝ) (hb : 0 < b) :
    ∀ᶠ T : ℝ in atTop, ∀ᶠ i in R.l, ∀ x, ‖x‖ ≤ R.h i ^ T →
      ‖iteratedFDeriv ℝ 3 ((A₁ i).chart.G 0 - field D₄ B₁ B₂ i) x‖ ≤ b * R.h i ^ K := by
  obtain ⟨a,ha,hv⟩ := ((eventually_gt_atTop (0:ℝ)).and (bound D 3)).exists
  have he := half_pos hb
  filter_upwards [eventually_ge_atTop L,eventually_gt_atTop (a+K)] with T hT hT'
  filter_upwards [R.scale,hv,shrink R hT' he,chart D,h 3 le_rfl (K+1),
    R.zero.eventually (gt_mem_nhds he)] with i hi hw hh hd hz hg x hx
  have hj := hx.trans (Real.rpow_le_rpow_of_exponent_ge hi.1 hi.2 hT)
  have ht : |(0:ℝ)| ≤ R.h i ^ P := by rw [abs_zero]; exact Real.rpow_nonneg hi.1.le _
  have hm : ‖(0:E 4)‖ ≤ R.h i ^ L := by rw [norm_zero]; exact (norm_nonneg _).trans hj
  have h₁ := hw 0 ht x hj 0 ht 0 hm
  rw [sub_zero,sub_zero,abs_zero,max_eq_right (norm_nonneg _)] at h₁
  have h₂ := h₁.trans ((mul_le_mul_of_nonneg_left hx
    (mul_nonneg ha.le (Real.rpow_nonneg hi.1.le _))).trans hh)
  unfold field at hz ⊢
  have hf := PairCubic.regular (D₄ i) (B₁ i) (B₂ i)
  rw [iteratedFDeriv_sub_apply ((hd.slice ht hj).of_le (by simp)) (hf.contDiffAt.of_le (by simp)),
    PairCubic.third]
  rw [iteratedFDeriv_sub_apply ((hd.slice ht hm).of_le (by simp)) (hf.contDiffAt.of_le (by simp)),
    Real.rpow_add_one hi.1.ne'] at hz
  refine (norm_sub_le_norm_sub_add_norm_sub _ (iteratedFDeriv ℝ 3 ((A₁ i).chart.G 0) 0) _).trans ?_
  linarith [mul_le_mul_of_nonneg_left hg.le (Real.rpow_nonneg hi.1.le K)]

lemma small (D : EndGraph.Graph R ν₀ Y₀ β U P₃ L P A₁ e₁)
    (h : Flat R A₁ (field D₄ B₁ B₂)) (K : ℝ) (hb : 0 < b) :
    ∀ᶠ T : ℝ in atTop, Small R A₁ (field D₄ B₁ B₂) T K b := by
  filter_upwards [cubic D h K hb,eventually_ge_atTop L,eventually_ge_atTop (0:ℝ)]
    with T hc hl ht J
  filter_upwards [hc,h 0 (by decide) J,h 1 (by decide) J,h 2 (by decide) J,
    chart D,R.scale] with i hi h₀ h₁ h₂ hd hs x hx
  refine descend (fun y hy => (hd.slice (t := 0) (by rw [abs_zero]; exact Real.rpow_nonneg hs.1.le _)
    (hy.trans (Real.rpow_le_rpow_of_exponent_ge hs.1 hs.2 hl))).sub
    (PairCubic.regular _ _ _).contDiffAt)
    (fun n hn => ?_) hi (Real.rpow_nonneg hs.1.le _) (mul_nonneg hb.le (Real.rpow_nonneg hs.1.le _))
    (Real.rpow_le_one hs.1.le hs.2 ht) hx
  interval_cases n <;> assumption

lemma tiny (D : EndGraph.Graph R ν₀ Y₀ β U P₃ L P A₁ e₁)
    (h : Flat R A₁ (field D₄ B₁ B₂)) (hc : 0 < c₀)
    (he : Coeff R ν₀ Y₀ ψ n₁ m₁ B₁ B₂ c₀) : ∀ᶠ T : ℝ in atTop, TinyRoots R T A₁ := by
  have hh : 0 < c₀/8 := by positivity
  filter_upwards [small D h 8 hh,eventually_ge_atTop L] with T hi hl
  exact SpatialJet.tiny D hi (lower hc he D₄) hh hl

end Corner.PairJet
