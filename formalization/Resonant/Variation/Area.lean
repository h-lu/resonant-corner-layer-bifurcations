module
public import Resonant.Variation.Jensen

/-! Integrating the circle inequality over all starting vectors gives a
fixed area bound, independent of the point in a smaller disk. -/
public noncomputable section
namespace Corner.Variation
open MeasureTheory Set Filter Topology Metric
open scoped ContDiff NNReal Real ComplexConjugate
set_option autoImplicit false
variable {f : ℂ → ℂ} {x w : ℂ} {r R : ℝ}
open Real

lemma move_integral (x z : ℂ) (hz : ‖z‖ = 1) (r : ℝ) (g : ℂ → ℝ) :
    (∫ w in closedBall (0 : ℂ) r, g (x + z*w)) = ∫ w in closedBall x r, g w := by
  let a : Circle := ⟨z, by change dist z 0 = 1; rwa [dist_zero_right]⟩
  have hm : MeasurePreserving (fun w : ℂ => x+z*w) volume volume :=
    (measurePreserving_add_left volume x).comp (rotation a).measurePreserving
  have hn : MeasurableEmbedding (fun w : ℂ => x+z*w) :=
    ((rotation a).toHomeomorph.trans (Homeomorph.addLeft x)).measurableEmbedding
  have he : (fun w : ℂ => x+z*w) ⁻¹' closedBall x r = closedBall 0 r := by
    ext w
    simp [mem_closedBall,dist_eq_norm,hz]
  have h := hm.restrict_preimage (isClosed_closedBall (x := x) (ε := r)).measurableSet
  rw [he] at h
  exact h.integral_comp hn g

lemma map_disk (hw : w ∈ closedBall (0:ℂ) r) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    x + z*w ∈ closedBall x r := by
  rw [mem_closedBall,dist_zero_right] at hw
  rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hz).trans hw

lemma average_weight (h : AnalyticOnNhd ℂ f (closedBall x r))
    (hw : w ∈ closedBall (0:ℂ) r) :
    2*π * weight f x ≤ ∫ θ in Ioc 0 (2*π), weight f (x + circleMap 0 1 θ * w) := by
  have ha : AnalyticOnNhd ℂ (fun z : ℂ => f (x+z*w)) (closedBall 0 |(1:ℝ)|) := by
    intro z hz
    rw [mem_closedBall,dist_zero_right,abs_one] at hz
    have he : AnalyticAt ℂ (fun y => x+y*w) z :=
      (analyticAt_const (v := x)).add (analyticAt_id.mul (analyticAt_const (v := w)))
    exact (h _ (map_disk hw hz)).comp (f := fun y => x+y*w) he
  have hs := submean ha
  rw [circleAverage,intervalIntegral.integral_of_le (by positivity),smul_eq_mul,
    le_inv_mul_iff₀ (by positivity)] at hs
  simpa only [weight,zero_mul,add_zero] using hs

lemma weight_area (h : AnalyticOnNhd ℂ f (closedBall x r)) :
    (volume.real (closedBall (0:ℂ) r)) * weight f x ≤ ∫ y in closedBall x r, weight f y := by
  let g := fun (w : ℂ) (θ : ℝ) => weight f (x + circleMap 0 1 θ * w)
  let S := closedBall (0:ℂ) r
  let I := Ioc 0 (2*π)
  have hi : Integrable (Function.uncurry g) ((volume.restrict S).prod (volume.restrict I)) := by
    have hc : ContinuousOn (Function.uncurry g) (S ×ˢ Icc 0 (2*π)) :=
      (weight_cont h.continuousOn).comp (show ContinuousOn
        (fun p : ℂ × ℝ => x+circleMap 0 1 p.2 * p.1) _ from by fun_prop)
        (fun p hp => map_disk hp.1 (by rw [norm_circleMap_zero,abs_one]))
    rw [Measure.prod_restrict]
    exact (hc.integrableOn_compact ((isCompact_closedBall ..).prod isCompact_Icc)).mono_set
      (prod_mono_right Ioc_subset_Icc_self)
  have hs : IsFiniteMeasure (volume.restrict S) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (isCompact_closedBall ..).measure_lt_top⟩
  have hj := setIntegral_mono_on (integrable_const (2*π * weight f x)) hi.integral_prod_left
    isClosed_closedBall.measurableSet (fun w hw => average_weight h hw)
  simp only [Function.uncurry] at hj
  rw [setIntegral_const,smul_eq_mul,integral_integral_swap hi] at hj
  have he (θ : ℝ) : (∫ w in S, g w θ) = ∫ y in closedBall x r, weight f y :=
    move_integral x _ (by rw [norm_circleMap_zero,abs_one]) r (weight f)
  simp only [he,setIntegral_const,I,Real.volume_real_Ioc,sub_zero,
    max_eq_left (show (0:ℝ) ≤ 2*π by positivity),smul_eq_mul] at hj
  exact (mul_le_mul_iff_right₀ (by positivity : 0 < 2*π)).mp
    ((mul_left_comm ..).le.trans hj)

end Corner.Variation
