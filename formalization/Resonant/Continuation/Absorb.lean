module
public import Resonant.Continuation.Carleman

/-! Exponential support and absorption of a bounded coefficient. -/
public noncomputable section
namespace Corner.UC
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ContDiff
set_option autoImplicit false
variable {N : ℕ} {u φ : Field N} {y : E N} {R C : ℝ}

lemma exp_support (hu : Continuous u) (hc : HasCompactSupport u) (hφ : Continuous φ)
    (h : ∀ᶠ τ : ℝ in atTop, (∫ x, (Real.exp (τ*φ x) * u x)^2) ≤ C)
    {x : E N} (hx : 0 < φ x) : u x = 0 := by
  by_contra hne
  obtain ⟨a,ha,hax⟩ := exists_between hx
  let f (t : E N) := min 1 (max 0 (φ t - a))
  let g (t : E N) := f t * u t ^ 2
  have hf : Continuous f := continuous_const.min (continuous_const.max
    (hφ.sub continuous_const))
  have hg : Continuous g := hf.mul (hu.pow 2)
  have hi : Integrable g := hg.integrable_of_hasCompactSupport (sq_compact hc).mul_left
  have hj : 0 < ∫ t, g t :=
    integral_pos_of_integrable_nonneg_ne_zero hg hi
      (fun t => mul_nonneg (le_min zero_le_one (le_max_left _ _)) (sq_nonneg _))
      (x := x) (mul_pos (lt_min one_pos (lt_max_of_lt_right (sub_pos.mpr hax)))
        (sq_pos_of_ne_zero hne)).ne'
  have ht : Tendsto (fun τ : ℝ => Real.exp (2*a*τ)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (mul_pos two_pos ha))
  obtain ⟨τ,hτ,hτ',hτ''⟩ := ((eventually_ge_atTop (0:ℝ)).and (h.and
    (ht.eventually (eventually_gt_atTop (C/(∫ t, g t)))))).exists
  have hl := (div_lt_iff₀ hj).mp hτ''
  apply hl.not_ge
  refine le_trans ?_ hτ'
  rw [← integral_const_mul]
  have hv : Continuous (fun t => Real.exp (τ*φ t)*u t) :=
    (Real.continuous_exp.comp (continuous_const.mul hφ)).mul hu
  refine integral_mono (hi.const_mul _) (sq_int hv hc.mul_left) ?_
  intro t
  change Real.exp (2*a*τ) * (f t * u t ^ 2) ≤ (Real.exp (τ*φ t)*u t)^2
  rcases le_total (φ t) a with h₁|h₁
  · rw [show f t = 0 by simp [f,sub_nonpos.mpr h₁],zero_mul,mul_zero]
    exact sq_nonneg _
  rw [mul_pow,sq (Real.exp _),← Real.exp_add]
  exact mul_le_mul (Real.exp_le_exp.mpr
    (by linarith [mul_le_mul_of_nonneg_left h₁ hτ]))
    (mul_le_of_le_one_left (sq_nonneg _) (min_le_left _ _))
    (mul_nonneg (le_min zero_le_one (le_max_left _ _)) (sq_nonneg _))
    (Real.exp_pos _).le

lemma weight_absorb (hR : 0 < R) (hu : ContDiff ℝ 2 u) (hc : HasCompactSupport u)
    (hs : ∀ x ∈ tsupport u, R ≤ radius y x ∧ radius y x ≤ 5*R/4)
    (he : ∀ x ∈ tsupport u, radius y x < 9*R/8 → (Lap u x)^2 ≤ C*u x^2) :
    ∀ᶠ τ : ℝ in atTop, (∫ x, (weight y (3*R/2) ((3*R/8)^2) τ x * u x)^2) ≤
      ∫ x, Lap u x ^ 2 := by
  have ht : Tendsto (fun τ : ℝ => τ*R) atTop atTop := tendsto_id.atTop_mul_const hR
  filter_upwards [eventually_ge_atTop (0:ℝ),ht.eventually (eventually_ge_atTop 1),
    ht.eventually (eventually_ge_atTop (|C|+1))] with τ hτ hτ₁ hτ₂
  let e := weight y (3*R/2) ((3*R/8)^2) τ
  have hw := weighted_bound y ((3*R/8)^2) τ hR hτ₁ hu hc hs
  have hE : Continuous e := (smooth_weight y (3*R/2) ((3*R/8)^2) τ (k := 1)).continuous
  let v (t : E N) := e t * u t
  have hi := sq_int (hE.mul hu.continuous) hc.mul_left
  have hj := sq_int (lap_cont hu) (lap_compact hc)
  have hk := sq_int (hE.mul (lap_cont hu)) (lap_compact hc).mul_left
  have hh : (∫ x, (e x * Lap u x)^2) ≤ |C| * (∫ x, v x ^ 2) + ∫ x, Lap u x ^ 2 := by
    rw [← integral_const_mul]
    erw [← integral_add (hi.const_mul |C|) hj]
    refine integral_mono hk ((hi.const_mul _).add hj) ?_
    intro t
    change (e t * Lap u t)^2 ≤ |C| * (e t * u t)^2 + Lap u t ^ 2
    by_cases ht : t ∈ tsupport u
    · rcases lt_or_ge (radius y t) (9*R/8) with h|h
      · have hh' := (he t ht h).trans
          (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg (u t)))
        rw [mul_pow,mul_pow, mul_left_comm |C|]
        exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left hh' (sq_nonneg _)) (sq_nonneg _)
      · have h₁ := (hs t ht).2
        have hφ : phase y (3*R/2) ((3*R/8)^2) t ≤ 0 := by
          unfold phase gap
          exact sub_nonpos.mpr (pow_le_pow_left₀ (by linarith) (by linarith) _)
        have hw' : e t ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hτ hφ)
        rw [mul_pow]
        exact le_add_of_nonneg_of_le (by positivity)
          (mul_le_of_le_one_left (sq_nonneg _) (by
            simpa using pow_le_pow_left₀ (show 0 ≤ e t from (Real.exp_pos _).le) hw' 2))
    · have hz : Lap u t = 0 := by
        rw [lap_congr (notMem_tsupport_iff_eventuallyEq.mp ht),lap (u := 0) contDiffAt_const]
        have hd (i : Fin N) : D i 0 = (0 : Field N) := by ext; simp [D]
        simp [hd]
      rw [hz]
      simp
      positivity
  have hm : 0 ≤ ∫ t, v t ^ 2 := integral_nonneg (fun _ => sq_nonneg _)
  change 8*τ*R * (∫ x, v x ^ 2) ≤ ∫ x, (e x * Lap u x)^2 at hw
  change (∫ x, v x ^ 2) ≤ _
  linarith [mul_le_mul_of_nonneg_right (show |C|+1 ≤ 8*τ*R by linarith) hm]

lemma propagate (hR : 0 < R) (hu : ContDiff ℝ 2 u) (hc : HasCompactSupport u)
    (hs : ∀ x ∈ tsupport u, R ≤ radius y x ∧ radius y x ≤ 5*R/4)
    (he : ∀ x ∈ tsupport u, radius y x < 9*R/8 → (Lap u x)^2 ≤ C*u x^2)
    {x : E N} (hx : radius y x < 9*R/8) : u x = 0 := by
  refine exp_support hu.continuous hc
    (smooth_phase y (3*R/2) ((3*R/8)^2) (k := 1)).continuous
    (weight_absorb hR hu hc hs he) ?_
  unfold phase gap
  exact sub_pos.mpr (pow_lt_pow_left₀ (by linarith) (by positivity) (by decide))

end Corner.UC
