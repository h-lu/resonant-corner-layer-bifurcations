module
public import Resonant.Reduce.Signs

@[expose] public noncomputable section
namespace Corner.Reduce
open Set Filter MeasureTheory Topology Metric TopologicalSpace TauCeti Physical Nonlinear Folds
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N k m : ℕ} {B : Base N} {x y : E N} {f g φ : Field N} {u v w z p q : X B}
    {h a b c μ : ℝ} {U : Family N}

variable {A : Resolution B h f} {I : Set ℝ} {ξ η : E k}

variable {n : ℕ} {C : Resolution B h g} {T : Part A (Icc (-a) a) k}
    {Lw : Part A (Iio (-a)) m} {R : Part C (Iio 0) n}
    {Z : Part C {0} n} {D : E k →L[ℝ] X B} {J : E k →L[ℝ] E k}



lemma form_bound (ha : 0 < a) (hw : ‖w‖ < a/4) (v : X B) :
    |pair B (twice w v) v| ≤ a/2 * pair B v v := by
  rw [pair_inner,pair_self,sq,← mul_assoc]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (twice_small ha hw v)
    (norm_nonneg _))

lemma below (Lw : Part A (Iio (-a)) m) (ha : 0 < a) (hw : ‖w‖ < a/4)
    {y : E m} (hy : y ≠ 0) :
    pair B (Lw.image y + twice w (Lw.put y)) (Lw.put y) < 0 := by
  have h1 := (abs_le.mp (form_bound ha hw (Lw.put y))).2
  rw [Lw.mass] at h1
  rw [map_add,add_apply]
  nlinarith [Lw.negative hy,mul_nonneg ha.le (sq_nonneg ‖y‖)]

lemma above (ha : 0 < a) (hw : ‖w‖ < a/4)
    (he : Acts h (A.base+h • w) v p) (ht : T.get v = 0) (hl : Lw.get v = 0) :
    0 ≤ pair B p v := by
  have h1 := lower_cut he.unshift ht hl
  rw [map_sub,sub_apply,← twice_apply] at h1
  have hh : 0 ≤ pair B v v := by rw [pair_self]; exact sq_nonneg _
  linarith [(abs_le.mp (form_bound ha hw v)).1,mul_nonneg ha.le hh]

lemma kernel_off (ha : 0 < a) (hw : ‖w‖ < a/4)
    (he : Acts h (A.base+h • w) v 0) (ht : T.get v = 0) :
    v = 0 := by
  have h1 := he.unshift
  rw [zero_sub,← twice_apply] at h1
  have hz : T.get (-(twice w v)) = 0 := by
    ext i
    rw [T.get_apply,A.diagonal h1,← T.get_apply,ht]
    simp
  have h2 : Acts h A.base v (T.rest (-(twice w v))) := by
    rwa [T.rest_apply,hz,map_zero,sub_zero]
  have h3 := T.unique ha ht h2
  rw [map_neg] at h3
  exact T.linear_zero ha hw (add_eq_zero_iff_eq_neg.mpr h3)

/-- The differential lifts the band coordinates. Its image under the full
operator belongs to the band, even when the unperturbed band contains zero. -/
structure Block (T : Part A (Icc (-a) a) k) (w : X B)
    (D : E k →L[ℝ] X B) (J : E k →L[ℝ] E k) : Prop where
  get : ∀ ξ, T.get (D ξ) = ξ
  acts : ∀ ξ, Acts h (A.base+h • w) (D ξ) (T.put (J ξ))

namespace Block
variable (H : Block T w D J)
include H

lemma symmetric : LinearMap.IsSymmetric J.toLinearMap := by
  intro x y
  have h := (H.acts x).symm (H.acts y) A.pos
  rw [T.adjoint,Folds.pair_comm (D x),T.adjoint,H.get,H.get,real_inner_comm x (J y)] at h
  exact h

lemma sum_form (he : Acts h (A.base+h • w) v p) (ht : T.get v = 0) (ξ : E k) :
    pair B (p+T.put (J ξ)) (v+D ξ) = pair B p v + ⟪J ξ,ξ⟫ := by
  have h := he.symm (H.acts ξ) A.pos
  rw [Folds.pair_comm v,T.adjoint,ht,inner_zero_right] at h
  rw [map_add (pair B),add_apply,map_add,h,add_zero,T.adjoint,map_add,ht,zero_add,H.get]

lemma kernel_proj (he : Acts h (A.base+h • w) v 0) : J (T.get v) = 0 := by
  have h := (H.acts (J (T.get v))).symm he A.pos
  rw [T.adjoint,map_zero] at h
  have hh : ⟪J (J (T.get v)),T.get v⟫ = ⟪J (T.get v),J (T.get v)⟫ :=
    H.symmetric _ _
  exact inner_self_eq_zero.mp (hh.symm.trans h)

end Block


end Corner.Reduce

