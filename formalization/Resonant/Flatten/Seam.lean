module
public import Resonant.Flatten.Adapted

/-! Compatibility of the transformed principal form with reflection,
and normalization of a defining function from the R2 outward normal. -/
public noncomputable section
namespace Corner.Flatten
open MeasureTheory Set Filter Topology Metric TopologicalSpace TauCeti Elliptic
open scoped RealInnerProductSpace ContDiff NNReal Distributions
set_option autoImplicit false
variable {N : ℕ} {e x y v : E N} {r : ℝ}
variable {s : ℝ} {V f : Field N} {Ω : Set (E N)} {F Φ : E N → E N}
variable {a : E N} {q : Field N}

lemma metric_seam (he : ‖e‖ = 1) {L : Endo N} {t : ℝ} (h : L (L.adjoint e) = t • e) (v w) :
    metric L (R e v) (R e w) = metric L v w := by
  have h₁ (z) : metric L e z = t * height e z := by
    change ⟪L.adjoint e,L.adjoint z⟫ = _
    rw [ContinuousLinearMap.adjoint_inner_right,h,real_inner_smul_left,height_eq]
  have h₂ (z) : metric L z e = t * height e z := by
    change ⟪L.adjoint z,L.adjoint e⟫ = _
    rw [real_inner_comm]
    exact h₁ z
  rw [reflect_eq he v,reflect_eq he w]
  simp only [map_sub,map_smul,sub_apply,smul_apply,h₁,h₂,height_one he,smul_eq_mul]
  ring

lemma seam (he : ‖e‖ = 1) (hx : height e x = 0) {t : ℝ}
    (h : fderiv ℝ F (Φ x) ((fderiv ℝ F (Φ x)).adjoint e) = t • e) :
    tensor F Φ x = mirror e (tensor F Φ) x := by
  ext v w
  rw [mirror,reflect_tangent he hx,twist_apply,tensor,smul_apply,smul_apply,smul_apply,smul_apply,
    metric_seam he h]

lemma normalize (h : Outward Ω a v) :
    ‖-v‖ = 1 ∧ ∃ q : Field N, ContDiffAt ℝ 4 q a ∧ q a = 0 ∧ gradient q a = -v ∧
      ∀ᶠ y in 𝓝 a, y ∈ Ω ↔ 0 < q y := by
  obtain ⟨f,hf,hz,hn,hs,rfl⟩ := h
  have hp := norm_pos_iff.mpr hn
  let b := ‖gradient f a‖⁻¹
  have hb : 0 < b := inv_pos.mpr hp
  refine ⟨by rw [norm_neg,norm_smul,Real.norm_eq_abs,abs_of_pos hb,inv_mul_cancel₀ hp.ne'],
    fun y => -b * f y,contDiffAt_const.mul (hf.of_le (by simp)),by simp [hz],?_,?_⟩
  · apply ext_inner_right ℝ
    intro w
    have hd := (hf.differentiableAt (by simp)).hasFDerivAt.const_mul (-b)
    rw [inner_gradient_left,hd.fderiv,inner_neg_left,real_inner_smul_left,inner_gradient_left]
    simp [b]
  · filter_upwards [hs] with y hy
    rw [hy,neg_mul,neg_pos]
    simpa using (show b * f y < b * 0 ↔ f y < 0 from mul_lt_mul_iff_right₀ hb).symm

end Corner.Flatten
