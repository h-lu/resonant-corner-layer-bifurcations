module
public import Mathlib.Analysis.Complex.JensenFormula
public import Mathlib.Analysis.Complex.Isometry
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! A logarithmic submean estimate. We need this for qualitative
smoothness of a separately smooth analytic family at a fixed index.
Bounds on a tail for each fixed derivative do not bound every order
simultaneously at a fixed index. -/
@[expose] public noncomputable section
namespace Corner.Variation
open MeasureTheory Set Filter Topology Metric
open scoped ContDiff NNReal Real ComplexConjugate
set_option autoImplicit false
variable {f : ℂ → ℂ} {x w : ℂ} {r R : ℝ}
open Real MeromorphicOn

def weight (f : ℂ → ℂ) (z : ℂ) := log (max 1 ‖f z‖)
lemma weight_nonneg (f : ℂ → ℂ) (z) : 0 ≤ weight f z := log_nonneg (le_max_left ..)

lemma weight_cont {S : Set ℂ} (h : ContinuousOn f S) : ContinuousOn (weight f) S :=
  ((continuousOn_const (c := (1:ℝ))).sup h.norm).log (fun _ _ => (lt_of_lt_of_le one_pos (le_max_left ..)).ne')

lemma submean (h : AnalyticOnNhd ℂ f (closedBall 0 |(1:ℝ)|)) :
    weight f 0 ≤ circleAverage (weight f) 0 1 := by
  rcases le_or_gt ‖f 0‖ 1 with ha|ha
  · rw [weight,max_eq_left ha,Real.log_one]
    exact circleAverage_nonneg_of_nonneg (fun _ _ => weight_nonneg _ _)
  have h0 : f 0 ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans ha)
  have hi : CircleIntegrable (weight f) 0 1 :=
    ContinuousOn.circleIntegrable zero_le_one
      ((weight_cont h.continuousOn).mono (by rw [abs_one]; exact sphere_subset_closedBall))
  refine le_trans ?_ (circleAverage_mono
    ((h.mono sphere_subset_closedBall).meromorphicOn.circleIntegrable_log_norm) hi ?_)
  · rw [weight,max_eq_right ha.le,h.circleAverage_log_norm h0]
    apply le_add_of_nonneg_left
    apply finsum_nonneg
    intro u
    by_cases hu : u ∈ closedBall (0 : ℂ) |(1:ℝ)|
    · apply mul_nonneg
      · have hh : 0 ≤ divisor f (closedBall 0 |(1:ℝ)|) u := h.divisor_nonneg u
        exact_mod_cast hh
      by_cases hz : u = 0
      · simp [hz]
      rw [zero_sub,norm_neg,one_mul]
      rw [mem_closedBall,dist_zero_right,abs_one] at hu
      exact log_nonneg (one_le_inv₀ (norm_pos_iff.mpr hz) |>.mpr hu)
    · rw [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hu,Int.cast_zero,zero_mul]
  · intro z _
    rcases eq_or_ne (f z) 0 with hz|hz
    · simpa [hz] using weight_nonneg f z
    · exact Real.log_le_log (norm_pos_iff.mpr hz) (le_max_right ..)

end Corner.Variation
