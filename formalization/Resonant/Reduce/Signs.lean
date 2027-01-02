module
public import Resonant.Reduce.Finite

@[expose] public noncomputable section
namespace Corner.Reduce
open Set Filter MeasureTheory Topology Metric TopologicalSpace TauCeti Physical Nonlinear Folds
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N k m : ℕ} {B : Base N} {x y : E N} {f g φ : Field N} {u v w z p q : X B}
    {h a b c μ : ℝ} {U : Family N}

variable {A : Resolution B h f} {I : Set ℝ} {ξ η : E k}



lemma Part.rayleigh (T : Part A I k) (ξ : E k) :
    pair B (T.image ξ) (T.put ξ) = ∑ i, A.val (T.ix i) * (ξ i)^2 := by
  rw [Folds.pair_comm,T.adjoint,dotE]
  exact Finset.sum_congr rfl fun i _ => by rw [T.image_get]; ring

lemma Part.mass (T : Part A I k) (ξ : E k) :
    pair B (T.put ξ) (T.put ξ) = ‖ξ‖^2 := by
  rw [T.adjoint,get_put,real_inner_self_eq_norm_sq]

lemma Part.negative (T : Part A (Iio a) k) (hξ : ξ ≠ 0) :
    pair B (T.image ξ) (T.put ξ) < a*‖ξ‖^2 := by
  have hm := dotE ξ ξ
  rw [real_inner_self_eq_norm_sq] at hm
  rw [T.rayleigh,hm,Finset.mul_sum]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp (show ξ.ofLp ≠ 0 from fun h => hξ (by ext i; exact congrFun h i))
  refine Finset.sum_lt_sum (fun j _ => ?_) ⟨i,Finset.mem_univ _,?_⟩
  · rw [sq]; exact mul_le_mul_of_nonneg_right (le_of_lt (T.mem j)) (mul_self_nonneg _)
  · rw [sq]; exact mul_lt_mul_of_pos_right (T.mem i) (mul_self_pos.mpr hi)

lemma Part.nonnegative (T : Part A (Iio a) k) (he : Acts h A.base v p) (hv : T.get v = 0) :
    a * pair B v v ≤ pair B p v := by
  refine hasSum_le ?_ ((A.parseval v v).mul_left a) (A.parseval p v)
  intro i
  rw [A.diagonal he,mul_assoc]
  by_cases hi : A.val i < a
  · rw [T.get_zero hv hi]; simp
  exact mul_le_mul_of_nonneg_right (not_lt.mp hi) (mul_self_nonneg _)

lemma Part.null (T : Part A {0} k) (ξ : E k) : Acts h A.base (T.put ξ) 0 := by
  have hh : T.image ξ = 0 := by
    rw [image_apply]
    exact Finset.sum_eq_zero fun i _ => by
      rw [show A.val (T.ix i) = 0 from T.mem i,zero_smul,smul_zero]
  rw [← hh]
  exact T.acts _

lemma Part.null_complete (T : Part A {0} k) (he : Acts h A.base v 0) (hv : T.get v = 0) :
    v = 0 := by
  apply A.total
  intro i
  by_cases hi : A.val i = 0
  · exact T.get_zero hv hi
  exact (mul_eq_zero.mp ((A.diagonal he i).symm.trans (map_zero _))).resolve_left hi

lemma lower_cut {L : Part A (Iio (-a)) m} {T : Part A (Icc (-a) a) k}
    (he : Acts h A.base v p) (hv : T.get v = 0) (hl : L.get v = 0) :
    a * pair B v v ≤ pair B p v := by
  refine hasSum_le ?_ ((A.parseval v v).mul_left a) (A.parseval p v)
  intro i
  rw [A.diagonal he,mul_assoc]
  by_cases hi : a ≤ A.val i
  · exact mul_le_mul_of_nonneg_right hi (mul_self_nonneg _)
  rcases lt_or_ge (A.val i) (-a) with ho|ho
  · rw [L.get_zero hl ho]; simp
  · rw [T.get_zero hv (show A.val i ∈ Icc (-a) a from ⟨ho,(not_le.mp hi).le⟩)]; simp

lemma separated (L : Part A (Iio (-a)) m) (T : Part A (Icc (-a) a) k) (η : E m) :
    T.get (L.put η) = 0 := by
  ext i
  rw [T.get_apply,L.outside (not_lt_of_ge (T.mem i).1)]
  rfl


end Corner.Reduce

