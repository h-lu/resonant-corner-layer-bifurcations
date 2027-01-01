module
public import Resonant.Reduce.Regular

@[expose] public noncomputable section
namespace Corner.Reduce
open Set Filter MeasureTheory Topology Metric TopologicalSpace TauCeti Physical Nonlinear Folds
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N k m : ℕ} {B : Base N} {x y : E N} {f g φ : Field N} {u v w z p q : X B}
    {h a b c μ : ℝ} {U : Family N}



lemma residual_one (B : Base N) (hr : Smooth B.d.closed (U h)) :
    ∃ p : X B, One p ∧ Realizes B (residual B.d U h) p := by
  have he : Smooth B.d.closed (residual B.d U h) :=
    fun x hx => (((contDiffAt_const.mul (Zoom.lap_inf (hr x hx))).add
      (((hr x hx).sub (B.ok.mean_smooth x hx)).pow 2)).sub
        ((B.ok.gap_smooth x hx).pow 2)).div_const _
  exact ⟨restricted B he,⟨_,fun x hx => (he _ hx).of_le (by simp),fun _ => rfl⟩,fun _ => rfl⟩

namespace Part
variable {A : Resolution B h (U h)} (T : Part A (Icc (-a) a) k) (ha : 0 < a) {ξ : E k}

lemma lift_inertia (Lw : Part A (Iio (-a)) m) (hb : ‖T.branch p ξ ha‖ < a/4)
    (hf : Solves B.d h f) (hu : Realizes B f (A.base+h • T.branch p ξ ha)) :
    LiftInertia B.d h f (fderiv ℝ (T.reduced ha p) ξ) m := by
  obtain ⟨C⟩ := resolution B A.pos hf.2.1
  have he : C.base = A.base+h • T.branch p ξ ha := ContinuousMap.ext hu
  have H : Block T (T.branch p ξ ha) (T.tangent p ξ ha) (T.jac p ξ ha) :=
    ⟨T.get_tangent ha hb,T.deriv_acts ha hb⟩
  obtain ⟨n,z,hJ,hi⟩ := H.inertia ha hb he Lw
  exact ⟨n,z,hJ,hi,fun hj => local_branch hf hu (H.linear_inj ha hb hj.1)⟩

end Part

lemma reduction (B : Base N) {D : Set (E N)} {M : ℕ} {θ C L : ℝ}
    (hD : Label B.d D) (hh : 0 < h) (hr : ClassicalField B.d (U h))
    (hu : Smooth B.d.closed (U h))
    (hsmall : ∀ f, Layer B.d D C M θ h f → ∀ x ∈ B.d.closed, |diff U h f x| < h^L/4)
    (hsign : ∀ g, (∀ x ∈ B.d.closed, |g x| < h^L/4) → ProfileSign B.d D (lift U h g)) :
    ReductionAt B.d D U C M θ L h := by
  obtain ⟨A⟩ := resolution B hh hr
  let a := h^L
  have ha : 0 < a := Real.rpow_pos_of_pos hh L
  obtain ⟨T⟩ := part A (Icc (-a) a) bddAbove_Icc
  obtain ⟨Lw⟩ := part A (Iio (-a)) bddAbove_Iio
  obtain ⟨p,hp,hpr⟩ := residual_one B hu
  choose w hs hw using T.represented ha hp
  refine ⟨_,_,T.fields,T.spectral,Lw.count,w,T.reduced ha p,T.global ha hpr hs hw,
    fun ξ ht => ?_,fun f hf => T.bijection ha hpr hw hf.2.1 (hsmall f hf)⟩
  have hb := (hw ξ).norm_lt ht.2.1
  have hf := T.kept_solves ha hpr hs hw ht
  have hm : Realizes B (U h) A.base := A.base_eq
  exact ⟨⟨hD,⟨hf,ht.2.2⟩,hsign _ ht.2.1⟩,(T.reduced_analytic ha hb).analyticAt,
    T.lift_inertia ha Lw hb hf (hm.add ((hw ξ).smul h))⟩


end Corner.Reduce

