module
public import Resonant.SpatialJet.Modulus

@[expose] public noncomputable section
namespace Corner.SpatialJet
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
open RadialJet
variable {W₁ : ℝ → E k → E k} {z₁ z₂ : ℝ × E k} {d₁ d₂ : ℝ}
  {Y₁ Y₂ : Type} [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁]
  [NormedAddCommGroup Y₂] [NormedSpace ℝ Y₂] {f₅ : Y₁ → Y₂} {O : Set Y₁}
  {z₃ z₄ : Y₁}
variable {F₁ : ι → E k → E k}

structure Comparable (R : Regime ι) (F₁ : ι → E k → E k) : Prop where
  smooth : ∀ i, ContDiff ℝ ∞ (F₁ i)
  localize : ∀ T > (0:ℝ), ∀ ε > (0:ℝ), ∀ᶠ i in R.l, ∀ x, ‖x‖ ≤ R.h i ^ T →
    ‖iteratedFDeriv ℝ 3 (F₁ i) x - iteratedFDeriv ℝ 3 (F₁ i) 0‖ ≤ ε

lemma fixed (R : Regime ι) (hf : ContDiff ℝ ∞ F) : Comparable R (fun _ => F) := by
  refine ⟨fun _ => hf,fun T hT ε hε => ?_⟩
  obtain ⟨δ,hδ,hh⟩ := Metric.continuousAt_iff.mp
    ((hf.continuous_iteratedFDeriv (m := 3) (by simp)).continuousAt (x := 0)) ε hε
  filter_upwards [(R.rpow hT).eventually (gt_mem_nhds hδ)] with i hi x hx
  rw [← dist_eq_norm]
  exact (hh (by rw [dist_zero_right]; exact hx.trans_lt hi)).le

lemma cubic (D : EndGraph.Graph R ν₀ Y₀ β U P₃ L P A₁ e₁) (hF : Comparable R F₁)
    (h : Origin R A₁ F₁) :
    ∀ᶠ T : ℝ in atTop, ∀ ε > (0:ℝ), ∀ᶠ i in R.l, ∀ x, ‖x‖ ≤ R.h i ^ T →
      ‖iteratedFDeriv ℝ 3 ((A₁ i).chart.G 0 - F₁ i) x‖ ≤ ε := by
  filter_upwards [space D 3,eventually_ge_atTop L,eventually_gt_atTop (0:ℝ)] with T hg hl ht ε hε
  have he : 0 < ε/3 := by positivity
  filter_upwards [R.scale,chart D,hg _ he,hF.localize _ ht _ he,
    h.cubic.eventually (ball_mem_nhds _ he)] with i hs hi hv hu hz x hx
  rw [dist_zero_right] at hz
  have hj := hx.trans (Real.rpow_le_rpow_of_exponent_ge hs.1 hs.2 hl)
  have hd {ξ : E k} := hi.slice (ξ := ξ) (t := 0) (by rw [abs_zero]; exact Real.rpow_nonneg hs.1.le _)
  rw [iteratedFDeriv_sub_apply ((hd hj).of_le (by simp))
    ((hF.smooth i).contDiffAt.of_le (by simp))]
  rw [iteratedFDeriv_sub_apply ((hd (ξ := 0) (by rw [norm_zero]; exact (norm_nonneg _).trans hj)).of_le (by simp))
    ((hF.smooth i).contDiffAt.of_le (by simp))] at hz
  apply le_trans (norm_sub_le_norm_sub_add_norm_sub _ (iteratedFDeriv ℝ 3 ((A₁ i).chart.G 0) 0) _)
  refine (add_le_add (hv _ hx) (le_trans (norm_sub_le_norm_sub_add_norm_sub _
    (iteratedFDeriv ℝ 3 (F₁ i) 0) _) (add_le_add hz.le
      (show _ ≤ ε/3 by rw [norm_sub_rev]; exact hu _ hx)))).trans (by linarith)

end Corner.SpatialJet
