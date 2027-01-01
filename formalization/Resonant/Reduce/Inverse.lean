module
public import Resonant.Reduce.Shift

@[expose] public noncomputable section
namespace Corner.Reduce
open Set Filter MeasureTheory Topology Metric TopologicalSpace TauCeti Physical Nonlinear Folds
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N k m : ℕ} {B : Base N} {x y : E N} {f g φ : Field N} {u v w z p q : X B}
    {h a b c μ : ℝ} {U : Family N}

variable {A : Resolution B h f} {I : Set ℝ} {ξ η : E k}

namespace Part
variable (T : Part A (Icc (-a) a) k)



def inv (ha : 0 < a) : X B →L[ℝ] X B :=
  (equivalence T.shifted (T.shifted_bij ha)).symm.toContinuousLinearMap.comp
    (h • (S B).comp T.rest)

lemma compact (ha : 0 < a) : IsCompactOperator (T.inv ha) :=
  (((S_compact B).comp_clm T.rest).smul h).clm_comp
    (equivalence T.shifted (T.shifted_bij ha)).symm.toContinuousLinearMap

lemma inv_eq (ha : 0 < a) (p : X B) : T.shifted (T.inv ha p) = h • S B (T.rest p) :=
  (equivalence T.shifted (T.shifted_bij ha)).apply_symm_apply _

lemma orth (ha : 0 < a) (p : X B) : T.get (T.inv ha p) = 0 :=
  T.shifted_low ha (T.inv_eq ha p) (T.get_rest _)

lemma solves (ha : 0 < a) (p : X B) : Acts h A.base (T.inv ha p) (T.rest p) := by
  have hh := T.shifted_eq.mp (T.inv_eq ha p)
  rwa [cut_apply,T.orth,map_zero,smul_zero,sub_zero] at hh

lemma unique (ha : 0 < a) (hz : T.get v = 0) (he : Acts h A.base v (T.rest p)) :
    v = T.inv ha p := by
  apply (T.shifted_bij ha).1
  rw [inv_eq,shifted_eq,cut_apply,hz,map_zero,smul_zero,sub_zero]
  exact he

lemma sharp (ha : 0 < a) (p : X B) : a * ‖emb B (T.inv ha p)‖ ≤ ‖emb B p‖ := by
  suffices h : (a * ‖emb B (T.inv ha p)‖)^2 ≤ ‖emb B p‖^2 by
    exact le_of_sq_le_sq h (norm_nonneg _)
  rw [mul_pow]
  refine hasSum_le (fun i => ?_) ((A.sum_sq _).mul_left (a^2)) (A.sum_sq _)
  by_cases hi : A.val i ∈ Icc (-a) a
  · rw [T.get_zero (T.orth ha p) hi,zero_pow (by decide : 2 ≠ 0),mul_zero]
    exact sq_nonneg _
  have hval : a < |A.val i| := lt_of_not_ge (mt abs_le.mp hi)
  have hh := A.diagonal (T.solves ha p) i
  rw [rest_out T p hi] at hh
  rw [hh,mul_pow]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  exact (pow_le_pow_left₀ ha.le hval.le 2).trans_eq (sq_abs _)

lemma norm_inv (ha : 0 < a) (p : X B) : ‖emb B (T.inv ha p)‖ ≤ a⁻¹ * ‖emb B p‖ := by
  rw [inv_mul_eq_div,le_div_iff₀ ha,mul_comm]
  exact T.sharp ha p

end Part


end Corner.Reduce

