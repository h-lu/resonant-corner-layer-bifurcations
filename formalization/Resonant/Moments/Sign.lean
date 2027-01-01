module
public import Resonant.Moments.Polynomial

/-! A nonzero inverse image of a strictly positive datum has a fixed sign
on either far end. Its sufficiently high even moments cannot cancel. -/
public noncomputable section
namespace Corner.Moments
open MeasureTheory Filter Set Topology
open scoped ContDiff
set_option autoImplicit false
variable {u V f : Line}

lemma positive_moments (hu : Continuous u) (hd : Decay.Exponential u)
    {R : ℝ} (hr : 0 < R) (ht : ∀ t, R ≤ |t| → 0 ≤ u t)
    (hp : ∃ x, 2*R+1 < x ∧ 0 < u x) :
    ∀ᶠ k : ℕ in atTop, Even k → 0 < ∫ t, t^k * u t := by
  let χ : Line := fun t => Real.smoothTransition (|t|-2*R)
  have hc : Continuous χ := Real.smoothTransition.continuous.comp
    (continuous_id.abs.sub continuous_const)
  have hz (t) (h : |t| ≤ 2*R) : χ t = 0 :=
    Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr h)
  have hχ (t) : 0 ≤ χ t := Real.smoothTransition.nonneg _
  have hχ' (t) : χ t ≤ 1 := Real.smoothTransition.le_one _
  let g := χ * u
  have hi : Integrable g :=
    (hd.swap (PolynomialGrowth.bounded one_pos (fun t => by
      rw [abs_of_nonneg (hχ t)]; exact hχ' t))).int (hc.mul hu)
  have hpos : 0 < ∫ t, g t := by
    obtain ⟨x,hx,hux⟩ := hp
    have he : χ x = 1 := Real.smoothTransition.one_of_one_le (by linarith [le_abs_self x])
    refine integral_pos_of_integrable_nonneg_ne_zero (hc.mul hu) hi ?_ (x := x) ?_
    · intro t
      rcases le_total R |t| with h|h
      · exact mul_nonneg (hχ _) (ht _ h)
      · simp [g,hz _ (show |t| ≤ 2*R by linarith)]
    · simpa [g,he] using hux.ne'
  have hh : Tendsto (fun n : ℕ => (2:ℝ)^n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  filter_upwards [hh.eventually (eventually_gt_atTop ((∫ t, |u t|) / (∫ t, g t)))]
    with k hk he
  have heq : (2*R)^k * (∫ t, g t) > R^k * (∫ t, |u t|) := by
    rw [mul_pow,mul_comm ((2:ℝ)^k),mul_assoc]
    exact mul_lt_mul_of_pos_left ((div_lt_iff₀ hpos).mp hk) (pow_pos hr _)
  have hu' := (hd.swap (PolynomialGrowth.coord_pow k)).int ((continuous_id.pow k).mul hu)
  have hbound : (2*R)^k * (∫ t, g t) ≤ (∫ t, t^k * u t) + R^k * (∫ t, |u t|) := by
    have hj := (hd.int hu).abs.const_mul (R^k)
    rw [← integral_const_mul,← integral_const_mul,← integral_add hu' hj]
    refine integral_mono (hi.const_mul _) (hu'.add hj) ?_
    intro t
    change (2*R)^k * (χ t*u t) ≤ t^k * u t + R^k * |u t|
    rw [← he.pow_abs t]
    rcases le_total R |t| with h|h
    · have hu₀ := ht t h
      have hh₁ : 0 ≤ R^k * |u t| := by positivity
      rcases le_total (2*R) |t| with h₂|h₂
      · exact le_add_of_le_of_nonneg (mul_le_mul
          (pow_le_pow_left₀ (by positivity) h₂ k) (mul_le_of_le_one_left hu₀ (hχ' _))
          (mul_nonneg (hχ _) hu₀) (by positivity)) hh₁
      · rw [hz _ h₂,zero_mul,mul_zero]
        positivity
    · rw [hz _ (by linarith),zero_mul,mul_zero]
      have h₁ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) h k) (abs_nonneg (u t))
      have h₂ := mul_le_mul_of_nonneg_left (neg_le_abs (u t)) (pow_nonneg (abs_nonneg t) k)
      linarith
  linarith

lemma sign (hV : Matched V) (hs : ShiftedSolve V f u 0)
    (hf : ∀ t, 0 < f t) (hd : Decay.Exponential u) (he : Function.Even u) :
    ∀ᶠ k : ℕ in atTop, Even k → (∫ t, t^k * u t) ≠ 0 := by
  obtain ⟨r,hr⟩ := eventually_atTop.1 (hV.tendsto.eventually (eventually_ge_atTop 1))
  let R := max 1 r
  have hR : 0 < R := one_pos.trans_le (le_max_left _ _)
  have hv (t) (ht : R ≤ t) : 1 ≤ V t := hr _ ((le_max_right _ _).trans ht)
  by_cases h : ∃ x, R ≤ x ∧ 0 ≤ u x
  · obtain ⟨x,hx,hux⟩ := h
    obtain ⟨C,_,hc⟩ := hd.bounded hs.1.continuous
    have hp : ∀ t, x ≤ t → -u t ≤ 0 := by
      refine Decay.half_max (u := -u) hs.1.neg one_pos (neg_nonpos.mpr hux)
        (fun t _ => (neg_le_abs (u t)).trans (hc _)) ?_
      intro t ht hu
      rw [show deriv (-u) = -deriv u from funext fun t => deriv.neg,deriv.neg,hs.second]
      simp only [Pi.neg_apply] at hu ⊢
      nlinarith [hf t, hv t (hx.trans ht)]
    have hh : ∃ y, 2*x+1 < y ∧ 0 < u y := by
      by_contra! hn
      let y := 2*x+2
      have hy : u =ᶠ[𝓝 y] (fun _ => 0) := by
        filter_upwards [lt_mem_nhds (show 2*x+1 < y by unfold y; linarith)] with t ht
        exact le_antisymm (hn t ht) (neg_nonpos.mp (hp t (by linarith)))
      have heq := congrFun hs.second y
      rw [hy.deriv.deriv_eq,hy.eq_of_nhds,deriv_const',deriv_const] at heq
      linarith [hf y]
    have hgood := positive_moments hs.1.continuous hd (hR.trans_le hx) (fun t ht => by
      have h₁ := neg_nonpos.mp (hp _ ht)
      rcases le_total 0 t with ht'|ht'
      · rwa [abs_of_nonneg ht'] at h₁
      · rwa [abs_of_nonpos ht',he] at h₁) hh
    exact hgood.mono fun _ hk hke => (hk hke).ne'
  · push Not at h
    have hgood := positive_moments hs.1.continuous.neg hd.neg hR (fun t ht => by
      have h₁ := h _ ht
      rcases le_total 0 t with ht'|ht'
      · rw [abs_of_nonneg ht'] at h₁
        exact neg_nonneg.mpr h₁.le
      · rw [abs_of_nonpos ht',he] at h₁
        exact neg_nonneg.mpr h₁.le)
      ⟨2*R+2,by linarith,neg_pos.mpr (h _ (by linarith))⟩
    filter_upwards [hgood] with k hk hke
    simpa only [Pi.neg_apply,mul_neg,integral_neg,neg_ne_zero] using (hk hke).ne'

end Corner.Moments
