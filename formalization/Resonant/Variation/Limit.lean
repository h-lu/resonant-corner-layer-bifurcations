module
public import Resonant.Variation.Box

/-! Uniform convergence of the dyadic slopes, including a uniform
bound in the time variable. -/
public noncomputable section
namespace Corner.Variation
open MeasureTheory Set Filter Topology Metric
open scoped ContDiff NNReal Real ComplexConjugate
set_option autoImplicit false
variable {f : ℂ → ℂ} {x w : ℂ} {r R : ℝ}
variable {t a d h C : ℝ} {g : ℝ → ℂ} {F : ℝ → ℂ → ℂ}
namespace Box
variable (b : Box F a d R C)
include b

lemma increments (hr : r < R) :
    ∀ᶠ n in atTop, ∀ t ∈ closedBall a d, ∀ z ∈ closedBall 0 r,
      ‖incr F d n t z‖ ≤ (3/2:ℝ)^(n+1) := by
  classical
  let good (n : ℕ) (t : ℝ) := ∀ z ∈ closedBall 0 r, ‖incr F d n t z‖ ≤ (3/2:ℝ)^(n+1)
  have sel (n) : ∃ t ∈ closedBall a d, good n t → ∀ u ∈ closedBall a d, good n u := by
    by_cases h : ∀ u ∈ closedBall a d, good n u
    · exact ⟨a,mem_closedBall_self b.pos.le,fun _ => h⟩
    push Not at h
    obtain ⟨u,hu,h'⟩ := h
    exact ⟨u,hu,fun h => (h' h).elim⟩
  choose u hu he using sel
  have hp := propagate (F := fun n => incr F d n (u n)) hr
    (le_trans (by norm_num : (1:ℝ) ≤ 4) (le_max_left _ (6*C/d)))
    (fun n => b.analytic_incr (hu n) n) (fun n _ hz => b.incr_bound (hu n) n hz) (by
      intro z hz
      obtain ⟨M,hM⟩ := b.incr_point hz
      exact ⟨M,fun n => hM _ (hu n) n⟩)
  exact hp.mono fun n hn => he n hn

lemma fast (hr : r < R) :
    ∃ k : ℕ, ∀ n ≥ k, ∀ t ∈ closedBall a d, ∀ z ∈ closedBall 0 r,
      dist (quot F d (n+1) t z) (quot F d n t z) ≤ 2 * (3/4:ℝ)^n := by
  obtain ⟨k,hk⟩ := eventually_atTop.mp (b.increments hr)
  refine ⟨k,fun n hn t ht z hz => ?_⟩
  have h := hk n hn t ht z hz
  rw [incr,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),← dist_eq_norm,pow_succ] at h
  rw [← mul_le_mul_iff_right₀ (by positivity : (0:ℝ)<2^n),mul_left_comm,← mul_pow]
  exact h.trans (by rw [show (2:ℝ)*(3/4)=3/2 from by norm_num,mul_comm]; gcongr; norm_num)

lemma error (hr : r < R) :
    ∃ k : ℕ, ∀ n ≥ k, ∀ t ∈ closedBall a d, ∀ z ∈ closedBall 0 r,
      dist (dt F t z) (quot F d n t z) ≤ 8 * (3/4:ℝ)^n := by
  obtain ⟨k,hk⟩ := b.fast hr
  refine ⟨k,fun n hn t ht z hz => ?_⟩
  have he (m) (hm : n ≤ m) :
      dist (quot F d m t z) (quot F d n t z) ≤ 8 * ((3/4:ℝ)^n - (3/4:ℝ)^m) := by
    induction m, hm using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      refine (dist_triangle _ (quot F d m t z) _).trans
        ((add_le_add (hk m (hn.trans hm) _ ht _ hz) ih).trans_eq ?_)
      rw [pow_succ]
      ring
  apply le_of_tendsto ((b.limit ht (closedBall_subset_closedBall hr.le hz)).dist
    (tendsto_const_nhds (x := quot F d n t z)))
  filter_upwards [eventually_ge_atTop n] with m hm
  exact (he m hm).trans (mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by norm_num))

lemma limit_bound (hr : r < R) :
    ∃ M, ∀ t ∈ closedBall a d, ∀ z ∈ closedBall 0 r, ‖dt F t z‖ ≤ M := by
  obtain ⟨k,hk⟩ := b.error hr
  refine ⟨8*(3/4:ℝ)^k + 2*C/d * 2^k,fun t ht z hz => ?_⟩
  exact (norm_le_norm_sub_add (dt F t z) (quot F d k t z)).trans
    (add_le_add (by rw [← dist_eq_norm]; exact hk k le_rfl _ ht _ hz)
      (b.quot_bound ht k (closedBall_subset_closedBall hr.le hz)))

lemma limit_analytic (hr : r < R) (ht : t ∈ closedBall a d) :
    AnalyticOnNhd ℂ (dt F t) (ball 0 r) := by
  obtain ⟨k,hk⟩ := b.error hr
  have hl : TendstoUniformlyOn (fun n => quot F d n t) (dt F t) atTop (ball 0 r) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hh : Tendsto (fun n : ℕ => 8*(3/4:ℝ)^n) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num)).const_mul 8
    filter_upwards [eventually_ge_atTop k,hh.eventually (gt_mem_nhds hε)] with n hn he z hz
    exact (hk n hn t ht z (ball_subset_closedBall hz)).trans_lt he
  refine (hl.tendstoLocallyUniformlyOn.differentiableOn ?_ isOpen_ball).analyticOnNhd isOpen_ball
  exact Eventually.of_forall fun n => (b.analytic ht n).differentiableOn.mono
    (ball_subset_closedBall.trans (closedBall_subset_closedBall hr.le))

end Box
end Corner.Variation
