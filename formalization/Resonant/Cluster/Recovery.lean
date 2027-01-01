module
public import Resonant.Cluster.Small
@[expose] public noncomputable section
namespace Corner.Cluster
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 450000
open Physical Nonlinear Folds Reduce
variable {N k n m : ℕ} {B : Base N} {x y : E N} {f g φ ψ : Field N}
    {u v w p q z : X B} {U : Family N} {a b h t μ ν r s ε : ℝ}
    {c : Line} {I J : Set ℝ} {ξ η : E k}
variable {β : Weight B}
variable {A : Spectrum β U h} {T : Frame B k} {D : MatrixR k}
open Away Isolate
variable {ι : Type} {R : Regime ι} {H Λ δ : ι → ℝ}
    {V W Q : ι → X B} {F : ι → Frame B k} {M : ι → MatrixR k} {flat : Bool}
variable {l : ι → Levels k}
open Mixed Crossing
open RankOne (boxes boxes_fst boxes_small boxes_iff boxed narrow narrow_iff narrowed narrow_var shrink_fst inv_power)
open LogBounds (ref)
variable {L d : ℝ} {τ : ι → ℝ}
variable {mode : Bool} {S₀ : ι → Set ℝ} {T₀ : ι → ℝ → Frame B k} {D₀ : ι → ℝ → MatrixR k}
variable {P₀ : ι → ℝ → System B k} {ζ : ι → ComplexAmp k} {ξ₀ : ι → E k} {σ : ι → ℝ}
variable {L₀ : ℝ} {κ : Type} {π : κ → ι} {R' : Regime κ}

lemma Scaled.recover (C : Scaled R τ P₀ δ d) {m : ℝ} (hm : d < m) :
    ∀ᶠ i in R.l, ∀ w : X B, ‖w‖ ≤ R.h i ^ m →
      ∀ ξ : E k, w + (P₀ i (τ i)).inv ((P₀ i (τ i)).error + w^2) = (P₀ i (τ i)).frame ξ →
        (P₀ i (τ i)).wR (R.h i ^ d) ξ = w := by
  obtain ⟨c,hc,he⟩ := system_unique (k := k) B
  filter_upwards [RankOne.norm_small (Y := OpC B) C.kernel hc,RankOne.shrink_bound R hm 1 hc,R.pos]
    with i hi hw hp w hn ξ hfix
  have hr := Real.rpow_pos_of_pos hp d
  refine he _ _ hr.ne' ?_ ξ w ?_ hfix
  · rwa [real_smul_c (Y := OpC B)]
  · rw [← Complex.ofReal_inv,real_smul_c,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hr).le,
      norm_up,inv_mul_eq_div,div_lt_iff₀ hr]
    exact hn.trans_lt (by rwa [one_mul] at hw)

lemma coord_bound {Y Z : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {A : ι → Y →L[ℝ] Z}
    (ht : Tendsto (fun i => R.h i ^ L₀ • A i) R.l (𝓝 0)) (L : ℝ) :
    ∀ᶠ i in R.l, ∀ w : Y, ‖w‖ ≤ R.h i ^ (L+L₀) → ‖A i w‖ ≤ R.h i ^ L := by
  filter_upwards [scaled_norm (Y := Y →L[ℝ] Z) (R := R) (d := L₀) ht zero_lt_one,R.pos]
    with i hi hp w hw
  rw [Real.rpow_add hp] at hw
  refine ((A i).le_opNorm w).trans ((mul_le_mul_of_nonneg_left hw (norm_nonneg _)).trans ?_)
  rw [mul_comm, mul_assoc]
  exact mul_le_of_le_one_right (Real.rpow_nonneg hp.le _) hi.le

lemma Patch.covers (C : Patch β U R τ S₀ mode δ T₀ D₀) (E : Setting β U c)
    (hs : Scaled R τ (fun i => flow β U c mode (R.h i) (T₀ i) (D₀ i)) δ d) :
    ∀ᶠ L₀ : ℝ in atTop, ∀ L > (0:ℝ), ∀ᶠ i in R.l,
      Covers β (T₀ i (τ i)) (factor c mode (R.h i) (τ i))
        (flow β U c mode (R.h i) (T₀ i) (D₀ i) (τ i))
        (R.h i ^ d) (R.h i ^ L) (R.h i ^ (L+L₀)) := by
  filter_upwards [eventually_scaled (C.take_path E 0).val,eventually_gt_atTop d] with L₀ ht hd L hL
  filter_upwards [coord_bound (R := R) (L₀ := L₀) ht L,
    hs.recover (m := L+L₀) (by linarith)] with i hi hj w hw
  exact ⟨hi w hw,hj w hw _⟩


end Corner.Cluster
