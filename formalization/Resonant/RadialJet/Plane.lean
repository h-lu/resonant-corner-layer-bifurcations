module
public import Resonant.RadialJet.Lower

@[expose] public noncomputable section
namespace Corner.RadialJet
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

structure Origin (R : Regime ι) (A : ι → ChartData B k) (F : ι → E k → E k) : Prop where
  flat : ∀ n ≤ 2, Cost R true (fun i => iteratedFDeriv ℝ n ((A i).chart.G 0 - F i) 0)
  cubic : Tendsto (fun i => iteratedFDeriv ℝ 3 ((A i).chart.G 0 - F i) 0) R.l (𝓝 0)

theorem plane (D : EndGraph.Graph R ν₀ Y₀ β U P₃ L P A₁ e₁)
    (G : Source ν₀ Y₀ L₁ ψ β U P₃)
    (hc : CentersAt R Y₀ L₁ n₁ (fun _ => 0) k)
    (ho : OnePair ν₀ Y₀ L₁ ψ)
    (h₃ : CubicDecay.Third ν₀ Y₀ L₁) :
    ∃ b > 0, Origin R A₁ (fun _ => radial b) := by
  obtain ⟨b,hb,hq⟩ := CenterBlocks.plane_limit G.hv G.model G.waves G.sep ho
  refine ⟨b,hb,fun _ hn => lower D G hc h₃ b hn,Metric.tendsto_nhds.mpr (fun ε hε => ?_)⟩
  let s := ε / 200000
  have hs : 0 < s := by unfold s; positivity
  filter_upwards [D.static.1.present,D.energy G 1,D.align.basis,
    R.down.eventually (hq s hs),hc,R.pos,R.zero.eventually (gt_mem_nhds hs)]
    with i hi he hf h₄ h₀ hp ht
  rw [Real.rpow_one] at he
  have hm := from_model (n := 3) (b := b) hi le_rfl hp.le hs.le he.1
    (fun x hx J hJ => by
      rw [ite_eq_left_iff.mpr (by simp)]
      exact (h₄ _ h₀.1 hf x J hJ).trans (mul_le_of_le_one_right hs.le
        (pow_le_one₀ (norm_nonneg _) hx)))
  rw [dist_zero_right]
  refine hm.trans_lt ?_
  norm_num [Nat.factorial]
  unfold s at *
  linarith

end Corner.RadialJet
