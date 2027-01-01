module
public import Resonant.Variation.Split

/-! A single contour for both roots, also at the double root. Taking
the two Cauchy formulas for the divided difference avoids differentiating
square roots of a moving minimum. -/
@[expose] public noncomputable section
namespace Corner.Variation
open MeasureTheory Set Filter Topology Metric
open scoped ContDiff NNReal Real ComplexConjugate
set_option autoImplicit false
variable {f : ℂ → ℂ} {x w : ℂ} {r R : ℝ}

abbrev angles := Icc (0:ℝ) (2*π)
def point (r : ℝ) := circleMap 0 r
def kernel (r : ℝ) (v : ℂ) (θ : ℝ) := point r θ * (point r θ ^ 2 - v)⁻¹
def contour (r : ℝ) (f : ℂ → ℂ) (v : ℂ) :=
  ((4*π:ℂ)⁻¹) * ∫ θ in angles, kernel r v θ * f (point r θ)

lemma point_norm (hr : 0 < r) (θ) : ‖point r θ‖ = r := by
  rw [point,norm_circleMap_zero,abs_of_pos hr]

lemma point_cont (r : ℝ) : Continuous (point r) := by unfold point; fun_prop

lemma sub_ne (hr : 0 < r) (hw : ‖w‖ < r) (θ) : point r θ - w ≠ 0 := by
  refine sub_ne_zero.mpr fun h => ?_
  exact hw.ne ((congrArg norm h.symm).trans (point_norm hr _))

lemma den_ne (hr : 0 < r) (hw : ‖w‖ < r^2) (θ) : point r θ ^ 2 - w ≠ 0 := by
  refine sub_ne_zero.mpr fun h => ?_
  exact hw.ne ((congrArg norm h.symm).trans (by rw [norm_pow,point_norm hr]))

lemma kernel_cont (hr : 0 < r) (hw : ‖w‖ < r^2) : Continuous (kernel r w) :=
  (point_cont r).mul ((((point_cont r).pow 2).sub continuous_const).inv₀ (den_ne hr hw))

lemma cauchy (hr : 0 < r) (hw : ‖w‖ < r) (hf : AnalyticOnNhd ℂ f (closedBall 0 r)) :
    IntegrableOn (fun θ => point r θ * (point r θ - w)⁻¹ * f (point r θ)) angles ∧
      (∫ θ in angles, point r θ * (point r θ - w)⁻¹ * f (point r θ)) = (2*π:ℂ) * f w := by
  have hc : Continuous (fun θ => f (point r θ)) :=
    hf.continuousOn.comp_continuous (point_cont r) (fun θ => by
      rw [mem_closedBall,dist_zero_right,point_norm hr])
  refine ⟨(((point_cont r).mul (((point_cont r).sub continuous_const).inv₀ (sub_ne hr hw))).mul
    hc).continuousOn.integrableOn_compact isCompact_Icc,?_⟩
  have h := hf.differentiableOn.circleIntegral_sub_inv_smul
    (w := w) (by rwa [mem_ball,dist_zero_right])
  rw [circleIntegral_def_Icc,smul_eq_mul] at h
  apply mul_left_cancel₀ Complex.I_ne_zero
  rw [← integral_const_mul]
  refine Eq.trans (b := (2 * π * Complex.I : ℂ) * f w) ?_ (by ring)
  rw [← h]
  apply integral_congr_ae
  filter_upwards with θ
  rw [deriv_circleMap,smul_eq_mul,smul_eq_mul]
  unfold point
  ring

lemma contour_eq (hr : 0 < r) (hx : ‖x‖ < r^2)
    (ha : AnalyticOnNhd ℂ f (closedBall 0 r)) (hf : f 0 = 0) :
    contour r f x = oddQ f x := by
  let w := Complex.sqrt x
  have hw : ‖w‖ < r := root_small hr hx
  have hw' : ‖-w‖ < r := by rwa [norm_neg]
  have hh : AnalyticOnNhd ℂ (dslope f 0) (closedBall 0 r) :=
    fun z hz => (ha z hz).dslope _
  obtain ⟨hi,he⟩ := cauchy hr hw hh
  obtain ⟨hj,hj'⟩ := cauchy hr hw' hh
  have hx' : w^2 = x := root_sq x
  have h : 2 * (∫ θ in angles, kernel r x θ * f (point r θ)) =
      (2*π:ℂ) * dslope f 0 w + (2*π:ℂ) * dslope f 0 (-w) := by
    rw [← he,← hj',← integral_add hi hj,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with θ
    have ha := sub_ne hr hw θ
    have hb := sub_ne hr hw' θ
    have hz : point r θ ≠ 0 := norm_pos_iff.mp (by rwa [point_norm hr])
    rw [kernel,← hx',dslope_of_ne _ hz,slope_def_field,hf,sub_zero,sub_zero,
      sq_sub_sq,sub_neg_eq_add]
    rw [sub_neg_eq_add] at hb
    field_simp
    ring
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [contour,oddQ,descend,Function.comp_apply,paired]
  change _ = (dslope f 0 w + dslope f 0 (-w)) / 2 / 2
  field_simp
  linear_combination 2*h

end Corner.Variation
