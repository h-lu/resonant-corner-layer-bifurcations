module
public import Resonant.Reduce.Global

@[expose] public noncomputable section
namespace Corner.Reduce
open Set Filter MeasureTheory Topology Metric TopologicalSpace TauCeti Physical Nonlinear Folds
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N k m : ℕ} {B : Base N} {x y : E N} {f g φ : Field N} {u v w z p q : X B}
    {h a b c μ : ℝ} {U : Family N}

variable {A : Resolution B h (U h)} {ξ η : E k}
namespace Part
variable (T : Part A (Icc (-a) a) k) (ha : 0 < a)



lemma projected (ξ : E k) (p : X B) :
    Acts h A.base (T.branch p ξ ha)
      (T.put (T.reduced ha p ξ) - (p + nonlinear ha (T.branch p ξ ha))) := by
  rw [reduced,map_add,map_add,T.image_cut,add_sub_assoc,← neg_sub,← sub_eq_add_neg,← rest_apply]
  exact T.branch_acts ha p ξ

lemma removes (p : X B) (ξ : E k) (hG : T.reduced ha p ξ = 0)
    (hb : ‖T.branch p ξ ha‖ < a/4) :
    Acts h A.base (T.branch p ξ ha) (-(p+(T.branch p ξ ha)^2)) := by
  have h := T.projected ha ξ p
  rwa [hG,map_zero,zero_sub,nonlinear_eq ha hb] at h

lemma on_band (hw : Acts h A.base v (-p)) :
    T.get (T.image (T.get v) + p) = 0 := by
  ext i
  have he := A.diagonal hw (T.ix i)
  rw [map_neg,← T.get_apply,← T.get_apply] at he
  rw [map_add,PiLp.add_apply,image_get,← he,neg_add_cancel]; rfl

lemma lift_back (hw : Acts h A.base v (-(p+v^2))) (hb : ‖v‖ < a/4) :
    v = T.branch p (T.get v) ha ∧ T.reduced ha p (T.get v) = 0 := by
  have hz := T.on_band hw
  have h1 := (T.acts (T.get v)).sub hw
  have h2 : T.image (T.get v) - -(p+v^2) = T.rest (p+v^2) := by
    rw [rest_apply,sub_neg_eq_add]
    rw [map_add,add_eq_zero_iff_eq_neg] at hz
    have he := congrArg T.put hz
    rw [map_neg,image_cut] at he
    rw [he]
    abel
  rw [h2] at h1
  have h3 := T.unique ha (show T.get (T.put (T.get v) - v) = 0 by rw [map_sub,get_put,sub_self]) h1
  have he : v = T.branch p (T.get v) ha := by
    refine (T.fixed ha p (T.get v)).choose_spec.2 v ?_
    change T.put (T.get v) - T.inv ha (p+nonlinear ha v) = v
    rw [nonlinear_eq ha hb,← h3,sub_sub_cancel]
  refine ⟨he,?_⟩
  rw [reduced,← he,nonlinear_eq ha hb]
  exact hz

end Part


end Corner.Reduce

