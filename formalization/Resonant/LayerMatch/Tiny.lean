module
public import Resonant.LayerMatch.Window

@[expose] public noncomputable section
namespace Corner.LayerMatch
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

variable {P₀ : Cluster.System B k}

lemma wave_bound (hx : P₀.RealAt r ξ) :
    ‖P₀.wR r ξ‖ ≤ 2 * ‖P₀.frame ξ - P₀.inv P₀.error‖ := by
  let w := P₀.wR r ξ
  have hs : 2 * ‖P₀.inv‖ * ‖w‖ ≤ 1 :=
    (mul_le_mul_of_nonneg_left (norm_re _) (by positivity)).trans hx.2.le
  have he := hx.fixed
  rw [map_add,add_comm (P₀.inv P₀.error),← add_assoc,← eq_sub_iff_add_eq] at he
  have hb : ‖P₀.inv (w ^ 2)‖ ≤ ‖P₀.inv‖ * (‖w‖ * ‖w‖) := by
    rw [sq]
    exact (P₀.inv.le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_mul_le ..) (norm_nonneg _))
  rw [← he]
  change ‖w‖ ≤ 2 * ‖w + P₀.inv (w^2)‖
  have h := norm_sub_le (w + P₀.inv (w^2)) (P₀.inv (w^2))
  rw [add_sub_cancel_right] at h
  linarith only [h,hb,mul_le_mul_of_nonneg_right hs (norm_nonneg w)]

structure Local (R : Regime ι) (τ : ι → ℝ) (A : ι → ChartData B k) (L : ℝ) : Prop where
  frame : Cost R false (fun i => ((A i).sys (τ i)).frame)
  inv : Cost R false (fun i => ((A i).sys (τ i)).inv)
  error : Cost R true (fun i => ((A i).sys (τ i)).error)
  wave : ∀ᶠ i in R.l, ∀ x, ‖x‖ ≤ R.h i ^ L →
    ((A i).sys (τ i)).RealAt (A i).scale x ∧
    Reduce.Realizes B ((A i).chart.w (τ i) x) (((A i).sys (τ i)).wR (A i).scale x)

lemma Local.tiny (H : Local R τ A₁ L) (hx : Cost R true ξ₀) (K : ℝ) :
    ∀ᶠ i in R.l, SupLE B.d ((A₁ i).chart.w (τ i) (ξ₀ i)) (R.h i ^ K) := by
  have hh := (apply_right H.frame hx).sub (apply_right H.inv H.error)
  have hc : Cost R true (fun i => ((A₁ i).sys (τ i)).wR (A₁ i).scale (ξ₀ i)) :=
    Cost.of_le (Rate.prod (Rate.const R two_pos.le) hh (Eventually.of_forall fun _ =>
      norm_nonneg _)) ((H.wave.and (hx L)).mono fun i h => wave_bound (h.1 _ h.2).1)
  filter_upwards [H.wave,hx L,hc K] with i he hx' h x hx
  rw [(he _ hx').2 ⟨x,hx⟩,← Real.norm_eq_abs]
  exact (ContinuousMap.norm_coe_le_norm _ _).trans h

end Corner.LayerMatch
