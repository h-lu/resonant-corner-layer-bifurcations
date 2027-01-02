module
public import Resonant.Variation.Area

/-! For holomorphic functions with at most exponential growth, pointwise
boundedness implies subexponential growth uniformly on smaller disks. -/
@[expose] public noncomputable section
namespace Corner.Variation
open MeasureTheory Set Filter Topology Metric
open scoped ContDiff NNReal Real ComplexConjugate
set_option autoImplicit false
variable {f : ℂ → ℂ} {x w : ℂ} {r R : ℝ}
open Real
variable {F : ℕ → ℂ → ℂ} {M : ℝ}

def smallLog (n : ℕ) (f : ℂ → ℂ) (z) := weight f z / ((n:ℝ)+1)

lemma small_nonneg (n) (f : ℂ → ℂ) (z) : 0 ≤ smallLog n f z :=
  div_nonneg (weight_nonneg ..) (by positivity)

lemma small_cont {S : Set ℂ} (n) (h : ContinuousOn f S) :
    ContinuousOn (smallLog n f) S := (weight_cont h).div_const _

lemma small_le {n : ℕ} (hM : 1 ≤ M) (h : ‖f x‖ ≤ M^(n+1)) : smallLog n f x ≤ log M := by
  have hh := log_le_log (zero_lt_one.trans_le (le_max_left ..))
    (max_le (one_le_pow₀ hM) h)
  rw [log_pow,Nat.cast_add,Nat.cast_one,mul_comm] at hh
  exact (div_le_iff₀ (by positivity : 0 < (n:ℝ)+1)).mpr hh

lemma small_iff {n : ℕ} (hM : 1 ≤ M) : smallLog n f x ≤ log M ↔ ‖f x‖ ≤ M^(n+1) := by
  refine ⟨fun h => ?_,small_le hM⟩
  have hp := zero_lt_one.trans_le hM
  apply (le_max_right (1 : ℝ) ‖f x‖).trans
  rw [← log_le_log_iff (by positivity) (by positivity),log_pow,Nat.cast_add,Nat.cast_one,mul_comm]
  exact (div_le_iff₀ (by positivity : 0 < (n:ℝ)+1)).mp h

lemma small_tendsto (h : ∃ C, ∀ n, ‖F n x‖ ≤ C) :
    Tendsto (fun n => smallLog n (F n) x) atTop (𝓝 0) := by
  obtain ⟨C,hC⟩ := h
  have ht : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  refine squeeze_zero (fun n => small_nonneg ..) (fun n => ?_)
    ((tendsto_const_nhds (x := log (max 1 C))).div_atTop ht)
  exact div_le_div_of_nonneg_right (log_le_log (by positivity)
    (max_le_max le_rfl (hC n))) (by positivity)

lemma small_integral (hM : 1 ≤ M)
    (ha : ∀ n, AnalyticOnNhd ℂ (F n) (closedBall 0 R))
    (h : ∀ n z, z ∈ closedBall 0 R → ‖F n z‖ ≤ M^(n+1))
    (hb : ∀ z ∈ closedBall 0 R, ∃ C, ∀ n, ‖F n z‖ ≤ C) :
    Tendsto (fun n => ∫ z in closedBall 0 R, smallLog n (F n) z) atTop (𝓝 0) := by
  have ht : (∫ _ in closedBall (0:ℂ) R, (0:ℝ)) = 0 := by simp
  rw [← ht]
  refine tendsto_integral_of_dominated_convergence (fun _ => log M)
    (fun n => (small_cont n (ha n).continuousOn).aestronglyMeasurable isClosed_closedBall.measurableSet)
    (continuousOn_const.integrableOn_compact (isCompact_closedBall ..)) (fun n => ?_) ?_
  · filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet] with z hz
    rw [Real.norm_eq_abs,abs_of_nonneg (small_nonneg ..)]
    exact small_le hM (h n z hz)
  · filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet] with z hz
    exact small_tendsto (hb z hz)

lemma propagate (hr : r < R) (hM : 1 ≤ M)
    (ha : ∀ n, AnalyticOnNhd ℂ (F n) (closedBall 0 R))
    (h : ∀ n z, z ∈ closedBall 0 R → ‖F n z‖ ≤ M^(n+1))
    (hb : ∀ z ∈ closedBall 0 R, ∃ C, ∀ n, ‖F n z‖ ≤ C) :
    ∀ᶠ n in atTop, ∀ z ∈ closedBall 0 r, ‖F n z‖ ≤ (3/2:ℝ)^(n+1) := by
  have hp : 0 < volume.real (closedBall (0:ℂ) (R-r)) :=
    ENNReal.toReal_pos (measure_closedBall_pos volume _ (sub_pos.mpr hr)).ne'
      (isCompact_closedBall ..).measure_lt_top.ne
  filter_upwards [(small_integral hM ha h hb).eventually
    (gt_mem_nhds (mul_pos hp (log_pos (by norm_num : (1:ℝ) < 3/2))))] with n hn z hz
  have hi := (small_cont n (ha n).continuousOn).integrableOn_compact
    (μ := volume) (isCompact_closedBall ..)
  have hs : closedBall z (R-r) ⊆ closedBall 0 R := closedBall_subset_closedBall'
    (by linarith [mem_closedBall.mp hz])
  have hj := setIntegral_mono_set (s := closedBall z (R-r)) hi (Eventually.of_forall (fun _ => small_nonneg ..))
    (Eventually.of_forall fun _ hu => hs hu)
  have hh := weight_area ((ha n).mono hs)
  apply (small_iff (by norm_num : (1:ℝ) ≤ 3/2)).mp
  apply (mul_le_mul_iff_right₀ hp).mp
  refine le_trans ?_ (hj.trans hn.le)
  simp only [smallLog,integral_div,← mul_div_assoc]
  exact div_le_div_of_nonneg_right hh (by positivity)

end Corner.Variation
