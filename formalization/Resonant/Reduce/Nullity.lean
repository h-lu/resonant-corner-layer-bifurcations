module
public import Resonant.Reduce.Index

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



lemma nullity (Z : Part C {0} n) :
    Module.finrank ℝ (LinearMap.ker J.toLinearMap) = n := by
  have hz (y : E n) : Acts h (A.base+h • w) (Z.put y) 0 := by rw [← he]; exact Z.null y
  let K := LinearMap.ker J.toLinearMap
  let r : E n →ₗ[ℝ] K := (T.get.toLinearMap.comp Z.put.toLinearMap).codRestrict K
    (fun y => H.kernel_proj (hz y))
  let s : K →ₗ[ℝ] E n := Z.get.toLinearMap.comp (D.toLinearMap.comp K.subtype)
  have hi : Function.Injective r := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    have hf : T.get (Z.put y) = 0 := congrArg Subtype.val hy
    have h0 := kernel_off ha hw (hz y) hf
    rw [← Z.get_put y,h0,map_zero]
  have hj : Function.Injective s := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    have hd := H.acts (y : E k)
    rw [← he,show J y = 0 from y.2,map_zero] at hd
    have h0 := Z.null_complete hd hy
    apply Subtype.ext
    change (y : E k) = 0
    rw [← H.get (y : E k),h0,map_zero]
  rw [← Negative.dim n]
  exact le_antisymm (LinearMap.finrank_le_finrank_of_injective hj)
    (LinearMap.finrank_le_finrank_of_injective hi)

lemma inertia (Lw : Part A (Iio (-a)) m) :
    ∃ n z, FiniteInertia J n z ∧ Inertia B.d h g (m+n) z := by
  obtain ⟨R⟩ := part C (Iio 0) bddAbove_Iio
  obtain ⟨Z⟩ := part C {0} bddAbove_singleton
  exact ⟨_,_,⟨H.symmetric,Negative.dim _,rfl,H.nullity ha hw he Z⟩,
    (le_antisymm (H.neg_le ha hw he Lw R) (H.le_neg ha hw he Lw R)) ▸ R.count,Z.count⟩

omit he in
lemma linear_inj (hj : Function.Injective J) (v : X B)
    (hv : L (h^3) (A.base+h • w) v = 0) : v = 0 := by
  have hv' : Acts h (A.base+h • w) v 0 := by rw [Acts,hv,map_zero,smul_zero]
  exact kernel_off ha hw hv' (hj ((H.kernel_proj hv').trans (map_zero _).symm))

end Block


end Corner.Reduce

