module
public import Resonant.Cluster.Spaces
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
variable {Z : Frame B k} {M : MatrixR k} {W : E k → X B} {G : E k → E k}
variable {y₁ y₂ b₁ : XC B} {ζ ζ' : ComplexAmp k} {K : Op B}
lemma up_apply (v : X B) (x : B.d.closed) : (field B).up v x = (v x : ℂ) := rfl
lemma re_apply (w : XC B) (x : B.d.closed) : (field B).re w x = (w x).re := rfl
lemma im_apply (w : XC B) (x : B.d.closed) : (field B).im w x = (w x).im := rfl
lemma amp_up (ξ : E k) : (amp k).up ξ = realAmp ξ := rfl
lemma amp_re (ζ : ComplexAmp k) (j : Fin k) : (amp k).re ζ j = (ζ j).re := rfl
lemma amp_im (ζ : ComplexAmp k) (j : Fin k) : (amp k).im ζ j = (ζ j).im := rfl

lemma norm_up (v : X B) : ‖(field B).up v‖ = ‖v‖ := by
  apply le_antisymm
  · refine (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun x => ?_
    rw [up_apply,Complex.norm_real]
    exact v.norm_coe_le_norm x
  · refine (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun x => ?_
    simpa only [up_apply,Complex.norm_real] using ((field B).up v).norm_coe_le_norm x

lemma norm_re (w : XC B) : ‖(field B).re w‖ ≤ ‖w‖ := by
  refine (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun x => ?_
  rw [re_apply,Real.norm_eq_abs]
  exact (Complex.abs_re_le_norm (w x)).trans (w.norm_coe_le_norm x)

lemma real_value (hi : (field B).im y₁ = 0) : y₁ = (field B).up ((field B).re y₁) :=
  (field B).ext ((field B).real _).symm (hi.trans ((field B).imag _).symm)

lemma re_sq (w : XC B) :
    (field B).re (w^2) = ((field B).re w)^2 - ((field B).im w)^2 := by
  ext x
  simp only [re_apply,im_apply,ContinuousMap.sub_apply,ContinuousMap.mul_apply,
    sq,Complex.mul_re]

lemma im_sq (w : XC B) :
    (field B).im (w^2) = (2:ℝ) • ((field B).re w * (field B).im w) := by
  ext x
  simp only [re_apply,im_apply,ContinuousMap.smul_apply,ContinuousMap.mul_apply,
    sq,Complex.mul_im,smul_eq_mul]
  ring

lemma up_sq (v : X B) : ((field B).up v)^2 = (field B).up (v^2) := by
  ext x
  simp only [up_apply,ContinuousMap.pow_apply,Complex.ofReal_pow]


end Corner.Cluster
