module
public import Resonant.Cubic.Concavity

/-! The fourth moment estimate in Lemma 10.2. An antiderivative with
zero endpoint values replaces the transport argument. -/
@[expose] public noncomputable section
namespace Corner.Cubic
open MeasureTheory Filter Set Topology
open scoped ContDiff
set_option autoImplicit false
variable {v : Normal} (hv : Calibrated v)

def test (v : Normal) (t : ℝ) :=
  6*v.φ 0 * v.φ t ^ 3 - 2*v.φ 0 ^ 2 * v.φ t ^ 2 - 4*v.φ t ^ 4

def primitive (v : Normal) (t : ℝ) :=
  v.φ 0 ^ 2 * v.φ t ^ 2 - 2*v.φ 0 * v.φ t ^ 3 + v.φ t ^ 4

lemma test_eq (v : Normal) (t : ℝ) : test v t =
    2*v.φ t ^ 2 * (v.φ 0 - v.φ t) * (2*v.φ t - v.φ 0) := by unfold test; ring

include hv
lemma test_compare {x : ℝ} (hx : 0 < x) (he : v.φ x = v.φ 0 / 2) (t : ℝ) (ht : 0 ≤ t) :
    rate v t * test v t ≤ rate v x * test v t := by
  have h₁ := decreasing hv
  have h₂ := rate_mono hv
  have h₃ : 0 ≤ 2*v.φ t ^ 2 * (v.φ 0 - v.φ t) :=
    mul_nonneg (by positivity)
      (sub_nonneg.mpr (h₁.antitoneOn (mem_Ici.mpr le_rfl) ht ht))
  rw [test_eq]
  rcases le_total t x with h|h
  · exact mul_le_mul_of_nonneg_right (h₂.monotoneOn ht hx.le h)
      (mul_nonneg h₃ (by linarith [h₁.antitoneOn ht hx.le h]))
  · exact mul_le_mul_of_nonpos_right (h₂.monotoneOn hx.le ht h)
      (mul_nonpos_of_nonneg_of_nonpos h₃ (by linarith [h₁.antitoneOn hx.le ht h]))

lemma primitive_deriv (t : ℝ) :
    HasDerivAt (primitive v) (rate v t * test v t) t := by
  have hd := hv.mode.transfer.du t
  convert (((hd.pow 2).const_mul (v.φ 0 ^ 2)).sub
    ((hd.pow 3).const_mul (2*v.φ 0))).add (hd.pow 4) using 1
  · rfl
  · simp only [rate,test]
    have h₀ := (hv.pos t).ne'
    field_simp
    ring

lemma primitive_int : Integrable (fun t => rate v t * test v t) := by
  have h₁ := hv.tail.value
  have h₂ := hv.tail.slope
  have h₃ := (((h₁.pow (by decide : 0 < 2)).coeff (6*v.φ 0)).sub
    (h₁.coeff (2*v.φ 0 ^ 2))).sub ((h₁.pow (by decide : 0 < 3)).coeff 4)
  have h : (fun t => rate v t * test v t) =
      fun t => -deriv v.φ t * (6*v.φ 0 * v.φ t ^ 2 - 2*v.φ 0 ^ 2 * v.φ t - 4*v.φ t ^ 3) := by
    funext t
    unfold rate test
    have h₀ := (hv.pos t).ne'
    field_simp
  rw [h]
  apply Decay.Exponential.int (h₂.neg.mul h₃)
  have hc := hv.smooth.continuous
  have hc' := hv.smooth.continuous_deriv (by simp)
  exact hc'.neg.mul (((continuous_const.mul (hc.pow 2)).sub (continuous_const.mul hc)).sub
    (continuous_const.mul (hc.pow 3)))

lemma power_int {k : ℕ} (hk : 0 < k) : Integrable (fun t => v.φ t ^ k) :=
  (hv.tail.value.pow hk).int (hv.smooth.continuous.pow _)

lemma q_pos : 0 < ∫ t, v.φ t ^ 3 :=
  integral_pos_of_integrable_nonneg_ne_zero (hv.smooth.continuous.pow _)
    (power_int hv (by decide)) (fun t => (pow_pos (hv.pos t) _).le) (pow_pos (hv.pos 0) _).ne'

lemma test_int : Integrable (test v) :=
  (((power_int hv (by decide : 0 < 3)).const_mul (6*v.φ 0)).sub
    ((power_int hv (by decide : 0 < 2)).const_mul (2*v.φ 0^2))).sub
    ((power_int hv (by decide : 0 < 4)).const_mul 4)

lemma test_half : 0 ≤ ∫ t in Ioi 0, test v t := by
  obtain ⟨x,hx,he⟩ := half_height hv
  have ht := hv.tail.value.1.lim
  have hp : Tendsto (primitive v) atTop (𝓝 0) := by
    unfold primitive
    simpa using (((ht.pow 2).const_mul (v.φ 0 ^ 2)).sub
      ((ht.pow 3).const_mul (2*v.φ 0))).add (ht.pow 4)
  have hh := integral_Ioi_of_hasDerivAt_of_tendsto' (a := 0)
    (fun t _ => primitive_deriv hv t) (primitive_int hv).integrableOn hp
  rw [show primitive v 0 = 0 by unfold primitive; ring,sub_zero] at hh
  have hm := setIntegral_mono_on (primitive_int hv).integrableOn
    ((test_int hv).const_mul (rate v x)).integrableOn measurableSet_Ioi
    (fun t (ht : t ∈ Ioi 0) => test_compare hv hx he t (le_of_lt ht))
  rw [hh,integral_const_mul] at hm
  exact nonneg_of_mul_nonneg_right hm (rate_pos hv x hx)

lemma test_full : 0 ≤ ∫ t, test v t := by
  have he : (fun t => test v (-t)) = test v := by
    ext t
    simp [test,hv.even t]
  have h := integral_comp_neg_Ioi 0 (test v)
  rw [he,neg_zero] at h
  rw [← integral_add_compl (measurableSet_Ioi (a := 0)) (test_int hv),compl_Ioi,← h]
  exact add_nonneg (test_half hv) (test_half hv)

lemma fourth : (∫ t, v.φ t ^ 4) ≤ 9/8 * (∫ t, v.φ t ^ 3)^2 := by
  have h := test_full hv
  have h₃ := (power_int hv (by decide : 0 < 3)).const_mul (6*v.φ 0)
  have h₂ := (power_int hv (by decide : 0 < 2)).const_mul (2*v.φ 0^2)
  have h₄ := (power_int hv (by decide : 0 < 4)).const_mul 4
  unfold test at h
  have h₅ : Integrable (fun t => 6*v.φ 0 * v.φ t ^ 3 - 2*v.φ 0 ^ 2 * v.φ t ^ 2) := h₃.sub h₂
  rw [integral_sub h₅ h₄,integral_sub h₃ h₂,integral_const_mul,
    integral_const_mul,integral_const_mul,hv.mode.2.2.1] at h
  nlinarith [sq_nonneg (2*v.φ 0-3*(∫ t, v.φ t ^ 3))]

end Corner.Cubic
