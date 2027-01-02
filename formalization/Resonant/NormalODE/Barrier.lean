module
public import Resonant.NormalODE.Potential
public import Resonant.Inverse.ForcedDecay

@[expose] public noncomputable section
namespace Corner.NormalODE
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {O K : Set X} {x y e : X} {F G U : X → Line} {σ t s : ℝ}
    {m n : ℤ} {i j k l : ℕ} {p q : X → ℝ} {u f V : Line}


variable {R C D ε : ℝ} {g : Line}

/-- Auxiliary exponential at the remote endpoint, with no common
polynomial bound in the parameters required. -/
lemma remote (h : PolynomialGrowth u) (he : 0 < ε) :
    ∀ᶠ t : ℝ in atTop, u t ≤ ε * Real.exp t := by
  obtain ⟨D,hD,k,hk⟩ := h
  have ht := (Real.tendsto_exp_div_pow_atTop k).eventually
    (eventually_ge_atTop (D*2^k/ε))
  filter_upwards [ht,eventually_ge_atTop (1:ℝ)] with t ht h₁
  have h0 : 0 < t := zero_lt_one.trans_le h₁
  have h2 := (le_div_iff₀ (pow_pos h0 k)).mp ht
  rw [div_mul_eq_mul_div,div_le_iff₀ he,mul_comm _ ε,mul_assoc,← mul_pow] at h2
  apply (le_abs_self _).trans ((hk _).trans (le_trans _ h2))
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (by rw [abs_of_pos h0]; linarith) k) hD.le

lemma poly_max (hs : ContDiff ℝ 2 u) (hu : PolynomialGrowth u) (hz : u R ≤ 0)
    (he : ∀ t, R ≤ t → 0 < u t → u t ≤ iteratedDeriv 2 u t) :
    ∀ t, R ≤ t → u t ≤ 0 := by
  intro t ht
  apply le_of_forall_pos_le_add
  intro ε heps
  let a := ε / Real.exp t
  have ha : 0 < a := div_pos heps (Real.exp_pos _)
  let g := fun s => a * Real.exp s
  have hg : ContDiff ℝ 2 g := contDiff_const.mul Real.contDiff_exp
  have hg' (s) : 0 < g s := mul_pos ha (Real.exp_pos _)
  have hi : (u-g) R ≤ 0 := sub_nonpos.mpr (hz.trans (hg' _).le)
  obtain ⟨B,hB⟩ := eventually_atTop.mp (remote hu ha)
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := R) (b := B)).exists_bound_of_continuousOn
    (hs.sub hg).continuous.continuousOn
  have hb (s) (h : R ≤ s) : (u-g) s ≤ |C| := by
    rcases le_total s B with h'|h'
    · exact (le_abs_self _).trans ((hC s ⟨h,h'⟩).trans (le_abs_self _))
    · exact (sub_nonpos.mpr (hB s h')).trans (abs_nonneg _)
  have hd (s) (h : R ≤ s) (hp : 0 < (u-g) s) :
      1 * (u-g) s ≤ deriv (deriv (u-g)) s := by
    have hv := iteratedDeriv_sub (x := s) (n := 2) hs.contDiffAt hg.contDiffAt
    have hw : iteratedDeriv 2 g s = g s := by
      rw [show g = fun s => a * Real.exp s from rfl, iteratedDeriv_const_mul_field]
      simp [iteratedDeriv_succ, iteratedDeriv_zero, Real.deriv_exp]
    rw [hw] at hv
    rw [one_mul, ← show iteratedDeriv 2 (u-g) s = deriv (deriv (u-g)) s by
      simp only [iteratedDeriv_succ,iteratedDeriv_zero],hv,Pi.sub_apply]
    exact sub_le_sub (he s h ((hg' s).trans (sub_pos.mp hp))) le_rfl
  have h := sub_nonpos.mp (Decay.half_max (hs.sub hg) one_pos hi hb hd t ht)
  simpa only [zero_add,g,a,div_mul_cancel₀ _ (Real.exp_pos _).ne'] using h

lemma step_compare (m : ℤ) :
    ∀ᶠ t : ℝ in atTop, 2 < t ∧ iteratedDeriv 2 (step m) t ≤ t^m := by
  filter_upwards [eventually_gt_atTop (2:ℝ),eventually_ge_atTop ((m:ℝ)*(m-1))]
    with t ht hm
  have h0 : 0 < t := by linarith
  refine ⟨ht,?_⟩
  rw [step_second _ ht,zpow_sub₀ h0.ne',← mul_div_assoc,div_le_iff₀ (by positivity),
    mul_comm (t^m)]
  exact mul_le_mul_of_nonneg_right (hm.trans (by norm_num; nlinarith)) (by positivity)

lemma power_bound (hs : ContDiff ℝ 2 u) (hu : PolynomialGrowth u)
    (hC : 0 < C) (hz : u R ≤ C*R^m)
    (hr : ∀ t, R ≤ t → 2 < t ∧ iteratedDeriv 2 (step m) t ≤ t^m)
    (he : ∀ t, R ≤ t → (t+1) * u t - C*t^(m+1) ≤ iteratedDeriv 2 u t ∨ u t ≤ 0) :
    ∀ t, R ≤ t → u t ≤ C*t^m := by
  let g := fun t => C * step m t
  have hg : ContDiff ℝ 2 g := contDiff_const.mul ((step_inf m).of_le (by simp))
  have hpos (t) (ht : R ≤ t) : g t = C*t^m := by rw [show g t = C * step m t from rfl,step_high _ (hr t ht).1.le]
  have hg0 (t) (ht : R ≤ t) : 0 < g t := by
    have := (hr t ht).1
    rw [hpos t ht]; positivity
  have hgPoly : PolynomialGrowth g := by
    obtain ⟨D,hD⟩ := (isCompact_Icc (a := (1:ℝ)) (b := 2)).exists_bound_of_continuousOn
      hg.continuous.continuousOn
    refine ⟨C+|D|,by positivity,m.toNat,fun t => ?_⟩
    have ht' : 1 ≤ 1 + |t| := by simp
    rcases le_total t 1 with ht|ht
    · simp only [g,step_low _ ht,mul_zero,abs_zero]; positivity
    rcases le_total t 2 with ht2|ht2
    · exact (hD t ⟨ht,ht2⟩).trans ((le_abs_self _).trans
        (le_trans (by linarith : |D| ≤ C+|D|) (le_mul_of_one_le_right
          (by positivity) (one_le_pow₀ ht'))))
    have h0 := zero_lt_one.trans_le ht
    simp only [g,step_high _ ht2,abs_of_pos (mul_pos hC (zpow_pos h0 m))]
    refine mul_le_mul (by simp) ?_ (by positivity) (by positivity)
    exact (zpow_le_zpow_right₀ ht (Int.self_le_toNat m)).trans
      (by rw [zpow_natCast]; exact pow_le_pow_left₀ h0.le (by linarith [le_abs_self t]) _)
  have hd : PolynomialGrowth (u-g) := by
    rw [show u-g = u+(fun _ => (-1:ℝ))*g by ext; simp [sub_eq_add_neg]]
    exact hu.add ((PolynomialGrowth.const (-1)).mul hgPoly)
  have hi : (u-g) R ≤ 0 := by rwa [Pi.sub_apply,hpos _ le_rfl,sub_nonpos]
  have hh (t) (ht : R ≤ t) (hp : 0 < (u-g) t) : (u-g) t ≤ iteratedDeriv 2 (u-g) t := by
    have h0 := (hr t ht).1
    have ht0 : 0 < t := by linarith
    have hy := (he _ ht).resolve_right (not_le.mpr ((hg0 t ht).trans (sub_pos.mp hp)))
    have hdd : iteratedDeriv 2 g t ≤ g t := by
      rw [hpos _ ht,show g = fun t => C * step m t from rfl,iteratedDeriv_const_mul_field]
      exact mul_le_mul_of_nonneg_left (hr t ht).2 hC.le
    rw [iteratedDeriv_sub (n := 2) hs.contDiffAt hg.contDiffAt,Pi.sub_apply]
    rw [zpow_add₀ ht0.ne',zpow_one,← mul_assoc,← hpos _ ht] at hy
    nlinarith [sub_pos.mp hp]
  intro t ht
  exact (sub_nonpos.mp (poly_max (hs.sub hg) hd hi hh t ht)).trans_eq (hpos t ht)

end Corner.NormalODE
