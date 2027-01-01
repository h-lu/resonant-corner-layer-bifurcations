module
public import Resonant.Reduce.Projected
public import Resonant.Zoom.Result

@[expose] public noncomputable section
namespace Corner.Reduce
open Set Filter MeasureTheory Topology Metric TopologicalSpace TauCeti Physical Nonlinear Folds
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N k m : ℕ} {B : Base N} {x y : E N} {f g φ : Field N} {u v w z p q : X B}
    {h a b c μ : ℝ} {U : Family N}

variable {A : Resolution B h f} {I : Set ℝ} {ξ η : E k}



lemma lift_classical (hr : ClassicalField B.d (U h)) (hw : ClassicalField B.d g) :
    ClassicalField B.d (lift U h g) := plus_field hr (smul_field hw h)

lemma lift_identity (hh : 0 < h) (hr : ClassicalField B.d (U h))
    (hw : ClassicalField B.d g) (hx : x ∈ B.d.closed) :
    F B.d h (lift U h g) x = h^2 * (P B.d h (U h) g x + (residual B.d U h x + g x^2)) := by
  have he : Lap (lift U h g) x = Lap (U h) x + h * Lap g x := by
    have hs := smul_field hw h
    exact ((hr.1 _ hx).laplacian_add (hs.1 _ hx)).trans (congrArg (Lap (U h) x + ·)
      (InnerProductSpace.laplacian_smul h (hw.1 _ hx)))
  rw [F,he]
  simp only [P,Lin,residual,F,lift,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  field_simp
  ring

lemma compatible {A : Resolution B h (U h)} (hp : Realizes B (residual B.d U h) p)
    (hg : ClassicalField B.d g) (hw : Realizes B g w) :
    Solves B.d h (lift U h g) ↔ Acts h A.base w (-(p+w^2)) := by
  constructor
  · intro hs
    refine Acts.of_classical A.pos hg A.base_eq hw ?_
    intro x hx
    have he := hs.2.2 x hx
    rw [lift_identity A.pos A.reg hg x.2] at he
    have ht := (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ A.pos.ne')
    rw [ContinuousMap.neg_apply,ContinuousMap.add_apply,ContinuousMap.pow_apply,← hw x,← hp x]
    exact eq_neg_of_add_eq_zero_left ht
  · intro he
    refine ⟨A.pos,lift_classical A.reg hg,fun x hx => ?_⟩
    let y : B.d.closed := ⟨x,subset_closure hx⟩
    have hi := A.action hg hw he y
    rw [ContinuousMap.neg_apply,ContinuousMap.add_apply,ContinuousMap.pow_apply,← hw y,← hp y] at hi
    rw [lift_identity A.pos A.reg hg y.2]
    change h^2 * (P B.d h (U h) g y + (residual B.d U h y + g y^2)) = 0
    rw [hi,neg_add_cancel,mul_zero]

def diff (U : Family N) (h : ℝ) (f : Field N) := h⁻¹ • (f-U h)

lemma lift_diff (U : Family N) (hh : 0 < h) (f : Field N) : lift U h (diff U h f) = f := by
  rw [lift,diff,smul_inv_smul₀ hh.ne',add_sub_cancel]

lemma diff_lift (U : Family N) (hh : 0 < h) (g : Field N) : diff U h (lift U h g) = g := by
  rw [diff,lift,add_sub_cancel_left,inv_smul_smul₀ hh.ne']

lemma diff_classical (hf : Solves B.d h f) (hr : ClassicalField B.d (U h)) :
    ClassicalField B.d (diff U h f) := smul_field (sub_classical hf.2.1 hr) _

lemma diff_solves (hf : Solves B.d h f) : Solves B.d h (lift U h (diff U h f)) := by
  rwa [lift_diff _ hf.1]

lemma diff_same {d : Data N} (he : Same d f g) (U : Family N) (h : ℝ) :
    Same d (diff U h f) (diff U h g) := by
  intro x hx
  simp [diff,he hx]

lemma lift_same {d : Data N} (he : Same d f g) (U : Family N) (h : ℝ) :
    Same d (lift U h f) (lift U h g) := by
  intro x hx
  simp [lift,he hx]

lemma bounds_same {d : Data N} {M : ℕ} {θ : ℝ} (hd : Geometry d)
    (he : Same d f g) (hf : Bounds d a M θ h f) : Bounds d a M θ h g := by
  refine ⟨hf.1,hf.2.1,fun y hy r hr j hj => ?_,fun x hx => ?_⟩
  · have ht : traceError d g r =ᶠ[𝓝 y] traceError d f r := by
      filter_upwards [(Zoom.at_reg hd hy r).self_of_nhds.continuousAt.eventually
        (hd.isOpen.eventually_mem (Zoom.in_tube hd hy hr))] with z hz
      simp only [traceError,he (subset_closure hz)]
    simp only [covNorm,Zoom.cov_congr d ht]
    exact hf.2.2.1 _ hy _ hr _ hj
  · rw [← he hx.1]
    exact hf.2.2.2 x hx


end Corner.Reduce

