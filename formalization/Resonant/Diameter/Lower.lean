module
public import Resonant.Diameter.Extremum
@[expose] public noncomputable section
namespace Corner.Diameter
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical RealInnerProductSpace ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 390000
variable {n : ℕ} {x y z u : E n} {K S T : Set (E n)} {a b c t r R : ℝ}
open MeasureTheory.Measure
variable {μ : Measure (E n)} [μ.IsAddHaarMeasure]

def unit (n : ℕ) := ball (0 : E n) 1
def scale (n : ℕ) : ℝ≥0∞ := 2^n / volume (unit n)
def model (n : ℕ) : Measure (E n) := scale n • volume

lemma finite_unit (μ : Measure (E n)) [μ.IsAddHaarMeasure] : μ (unit n) ≠ ∞ :=
  measure_ball_lt_top.ne

lemma positive_unit (μ : Measure (E n)) [μ.IsAddHaarMeasure] : μ (unit n) ≠ 0 :=
  (measure_ball_pos μ _ one_pos).ne'

lemma unit_model (n : ℕ) : model n (unit n) = 2^n :=
  ENNReal.div_mul_cancel (positive_unit _) (finite_unit _)

lemma model_ball (x : E n) (hr : 0 ≤ r) :
    model n (closedBall x r) = ENNReal.ofReal (2*r) ^ n := by
  rw [model,_root_.smul_apply,smul_eq_mul,addHaar_closedBall _ _ hr]
  rw [show Module.finrank ℝ (E n) = n by simp [E],ENNReal.ofReal_pow hr]
  rw [mul_left_comm,show scale n * volume (ball (0:E n) 1) = _ from unit_model n,
    ENNReal.ofReal_mul zero_le_two,mul_pow,mul_comm]
  simp

lemma small_model [NeZero n] (hK : Bornology.IsBounded K) :
    model n K ≤ ediam K ^ (n:ℝ) := by
  have ht : ENNReal.ofReal (diam K) = ediam K :=
    ENNReal.ofReal_toReal (isBounded_iff_ediam_ne_top.mp hK)
  have h : volume K ≤ volume (closedBall (0:E n) (diam K / 2)) := by
    rcases (diam_nonneg (s := K)).lt_or_eq with he|he
    · refine (measure_mono subset_closure).trans (isodiametric hK.isCompact_closure
        ?_ (half_pos he))
      rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),← diam_closure]
      exact fun _ hx _ hy => dist_le_diam_of_mem hK.closure hx hy
    have hz : ediam K = 0 := by rw [← ht,← he,ENNReal.ofReal_zero]
    rw [(ediam_eq_zero_iff.mp hz).measure_zero]
    exact bot_le
  refine le_trans (b := model n (closedBall (0:E n) (diam K/2)))
    (mul_le_mul_right h (scale n)) ?_
  rw [model_ball _ (div_nonneg diam_nonneg zero_le_two),mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),
    ht,ENNReal.rpow_natCast]

theorem lower [NeZero n] : (2:ℝ≥0∞)^n ≤ μH[(n:ℝ)] (unit n) := by
  have he : model n ≤ μH[(n:ℝ)] :=
    le_hausdorffMeasure _ _ 1 zero_lt_one fun K hk =>
      small_model (isBounded_iff_ediam_ne_top.mpr (ne_top_of_le_ne_top ENNReal.one_ne_top hk))
  exact (unit_model n).symm.trans_le (Measure.le_iff'.mp he _)


end Corner.Diameter
