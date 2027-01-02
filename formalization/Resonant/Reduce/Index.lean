module
public import Resonant.Reduce.Blocks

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

namespace Block
variable (H : Block T w D J) (ha : 0 < a) (hw : ‖w‖ < a/4) (he : C.base = A.base+h • w)
include H ha hw he



lemma le_neg (Lw : Part A (Iio (-a)) m) (R : Part C (Iio 0) n) :
    m + (Negative.indices H.symmetric).ncard ≤ n := by
  let hs := H.symmetric
  let r : E m × Negative.Dom hs →ₗ[ℝ] E n :=
    R.get.toLinearMap.comp ((Lw.put.toLinearMap.comp (LinearMap.fst ℝ _ _)) +
      (D.toLinearMap.comp ((Negative.write hs).comp (LinearMap.snd ℝ _ _))))
  have hi : Function.Injective r := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨y,z⟩ hz
    change R.get (Lw.put y + D (Negative.write hs z)) = 0 at hz
    have hu : Acts h (A.base+h • w) (Lw.put y) (Lw.image y + twice w (Lw.put y)) :=
      (Lw.acts y).shift w
    have ht := H.sum_form hu (separated Lw T y) (Negative.write hs z)
    have h1 := hu.add (H.acts (Negative.write hs z))
    rw [← he] at h1
    have hp := R.nonnegative h1 hz
    rw [zero_mul,ht] at hp
    by_cases hy : y = 0
    · subst y
      by_cases hu : z = 0
      · exact Prod.ext rfl hu
      simp only [map_zero,zero_add] at hp
      exact False.elim (not_lt_of_ge hp (Negative.negative hs hu))
    have hh := below Lw ha hw hy
    by_cases hu : z = 0
    · subst z
      rw [map_zero,map_zero,inner_zero_right,add_zero] at hp
      exact False.elim (not_lt_of_ge hp hh)
    exact False.elim (not_lt_of_ge hp (add_neg hh (Negative.negative hs hu)))
  have h := LinearMap.finrank_le_finrank_of_injective hi
  rwa [Module.finrank_prod,Negative.dim,Negative.dim,Negative.rank] at h

lemma neg_le (Lw : Part A (Iio (-a)) m) (R : Part C (Iio 0) n) :
    n ≤ m + (Negative.indices H.symmetric).ncard := by
  let hs := H.symmetric
  let r : E n →ₗ[ℝ] E m × Negative.Dom hs :=
    (Lw.get.toLinearMap.comp (R.put.toLinearMap -
      D.toLinearMap.comp (T.get.toLinearMap.comp R.put.toLinearMap))).prod
      ((Negative.read hs).comp (T.get.toLinearMap.comp R.put.toLinearMap))
  have hi : Function.Injective r := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    by_contra hne
    let ξ := T.get (R.put y)
    have h1 : Lw.get (R.put y - D ξ) = 0 := congrArg Prod.fst hy
    have h2 : Negative.read hs ξ = 0 := congrArg Prod.snd hy
    have h3 : T.get (R.put y - D ξ) = 0 := by rw [map_sub,H.get,sub_self]
    have hr := R.acts y
    rw [he] at hr
    have h4 := hr.sub (H.acts ξ)
    have hp := add_nonneg (above ha hw h4 h3 h1) (Negative.nonnegative hs ξ h2)
    rw [← H.sum_form h4 h3 ξ,sub_add_cancel,sub_add_cancel] at hp
    have hn := R.negative hne
    rw [zero_mul] at hn
    exact not_lt_of_ge hp hn
  have h := LinearMap.finrank_le_finrank_of_injective hi
  rwa [Module.finrank_prod,Negative.dim,Negative.dim,Negative.rank] at h

end Block

end Corner.Reduce

