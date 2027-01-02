module
public import Resonant.Cluster.Forms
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
variable {Lw : Band A (Iio 0 \ I) m} {C : Resolution B h g}
    {Z : Frame B k} {M : MatrixR k}
/- Compare the weighted splitting directly to the ordinary spectrum of
the lifted solution using the two injections of Reduce.Index. -/
namespace Tangent
variable (H : Tangent β h (A.base+h • w) T Z M) (ha : 0 < a) (hw : Narrow β a w)
    (sp : Spans A I T) (ext : Exterior A I a) (he : C.base = A.base+h • w)
include H ha hw sp ext he

lemma le_neg (Lw : Band A (Iio 0 \ I) m) (R : Part C (Iio 0) n) :
    m + (Negative.indices H.symmetric).ncard ≤ n := by
  let hs := H.symmetric
  let r : E m × Negative.Dom hs →ₗ[ℝ] E n :=
    R.get.toLinearMap.comp ((Lw.put.toLinearMap.comp (LinearMap.fst ℝ _ _)) +
      (Z.toLinearMap.comp ((Negative.write hs).comp (LinearMap.snd ℝ _ _))))
  have hi : Function.Injective r := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨y,z⟩ hz
    change R.get (Lw.put y + Z (Negative.write hs z)) = 0 at hz
    have hu : Acts h (A.base+h • w) (Lw.put y) (Lw.force y + twice w (Lw.put y)) :=
      (Lw.invariant y).shift w
    have ht := H.sum_form hu (sp.separated Lw y) (Negative.write hs z)
    have h1 := hu.add (H.acts (Negative.write hs z))
    rw [← he] at h1
    have hp := R.nonnegative h1 hz
    rw [zero_mul,ht] at hp
    by_cases hy : y = 0
    · subst y
      by_cases hu : z = 0
      · exact Prod.ext rfl hu
      simp only [Band.force,map_zero,mul_zero,zero_add] at hp
      exact False.elim (not_lt_of_ge hp (Negative.negative hs hu))
    have hh := ext.below ha hw Lw hy
    by_cases hu : z = 0
    · subst z
      rw [map_zero,map_zero,inner_zero_right,add_zero] at hp
      exact False.elim (not_lt_of_ge hp hh)
    exact False.elim (not_lt_of_ge hp (add_neg hh (Negative.negative hs hu)))
  have h := LinearMap.finrank_le_finrank_of_injective hi
  rwa [Module.finrank_prod,Negative.dim,Negative.dim,Negative.rank] at h

lemma neg_le (Lw : Band A (Iio 0 \ I) m) (R : Part C (Iio 0) n) :
    n ≤ m + (Negative.indices H.symmetric).ncard := by
  let hs := H.symmetric
  let r : E n →ₗ[ℝ] E m × Negative.Dom hs :=
    ((get β m Lw.put).toLinearMap.comp (R.put.toLinearMap -
      Z.toLinearMap.comp ((get β k T).toLinearMap.comp R.put.toLinearMap))).prod
      ((Negative.read hs).comp ((get β k T).toLinearMap.comp R.put.toLinearMap))
  have hi : Function.Injective r := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    by_contra hne
    let ξ := (get β k T) (R.put y)
    have h1 : (get β m Lw.put) (R.put y - Z ξ) = 0 := congrArg Prod.fst hy
    have h2 : Negative.read hs ξ = 0 := congrArg Prod.snd hy
    have h3 : (get β k T) (R.put y - Z ξ) = 0 := by rw [map_sub,H.left,sub_self]
    have hr := R.acts y
    rw [he] at hr
    have h4 := hr.sub (H.acts ξ)
    have hp := add_nonneg (ext.above (Lw := Lw) ha sp hw h4 h3 h1) (Negative.nonnegative hs ξ h2)
    rw [← H.sum_form h4 h3 ξ,sub_add_cancel,sub_add_cancel] at hp
    have hn := R.negative hne
    rw [zero_mul] at hn
    exact not_lt_of_ge hp hn
  have h := LinearMap.finrank_le_finrank_of_injective hi
  rwa [Module.finrank_prod,Negative.dim,Negative.dim,Negative.rank] at h

end Tangent

end Corner.Cluster
