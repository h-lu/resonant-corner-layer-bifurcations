module
public import Resonant.Variation.Dyadic

/-! Difference quotients on a product of a time interval and a disk.
The uniform norm only enters at order zero. -/
@[expose] public noncomputable section
namespace Corner.Variation
open MeasureTheory Set Filter Topology Metric
open scoped ContDiff NNReal Real ComplexConjugate
set_option autoImplicit false
variable {f : ℂ → ℂ} {x w : ℂ} {r R : ℝ}
variable {t a d h C : ℝ} {g : ℝ → ℂ} {F : ℝ → ℂ → ℂ}

def quot (F : ℝ → ℂ → ℂ) (d : ℝ) (n : ℕ) (t : ℝ) (z : ℂ) :=
  slopeAt (fun s => F s z) t (step d n)
def incr (F : ℝ → ℂ → ℂ) (d : ℝ) (n : ℕ) (t : ℝ) (z : ℂ) :=
  (2:ℝ)^n • (quot F d (n+1) t z - quot F d n t z)
def dt (F : ℝ → ℂ → ℂ) (t : ℝ) (z : ℂ) := deriv (fun u => F u z) t

structure Box (F : ℝ → ℂ → ℂ) (a d R C : ℝ) : Prop where
  pos : 0 < d
  nonneg : 0 ≤ C
  smooth : ∀ z ∈ closedBall 0 R, ∀ t ∈ closedBall a (2*d), ContDiffAt ℝ ∞ (fun u => F u z) t
  hol : ∀ t ∈ closedBall a (2*d), AnalyticOnNhd ℂ (F t) (closedBall 0 R)
  bound : ∀ t ∈ closedBall a (2*d), ∀ z ∈ closedBall 0 R, ‖F t z‖ ≤ C

namespace Box
variable (b : Box F a d R C)
include b

lemma base (ht : t ∈ closedBall a d) : t ∈ closedBall a (2*d) :=
  closedBall_subset_closedBall (by linarith [b.pos]) ht

lemma add (ht : t ∈ closedBall a d) (n) : t+step d n ∈ closedBall a (2*d) :=
  step_mem ht b.pos n ⟨le_add_of_nonneg_right (step_pos b.pos n).le,le_rfl⟩

lemma analytic (ht : t ∈ closedBall a d) (n) :
    AnalyticOnNhd ℂ (quot F d n t) (closedBall 0 R) := by
  intro z hz
  have h := (b.hol _ (b.add ht n) z hz).sub (b.hol _ (b.base ht) z hz)
  have he : quot F d n t = (fun _ : ℂ => (((step d n)⁻¹ : ℝ) : ℂ)) *
      (F (t + step d n) - F t) := by
    ext1 z
    simp [quot,slopeAt]
  rw [he]
  exact analyticAt_const.mul h

lemma analytic_incr (ht : t ∈ closedBall a d) (n) :
    AnalyticOnNhd ℂ (incr F d n t) (closedBall 0 R) := by
  have he : incr F d n t = (fun _ : ℂ => (((2:ℝ)^n) : ℂ)) *
      (quot F d (n+1) t - quot F d n t) := by ext1 z; simp [incr]
  rw [he]
  exact fun z hz => analyticAt_const.mul ((b.analytic ht _ z hz).sub (b.analytic ht _ z hz))

lemma quot_bound (ht : t ∈ closedBall a d) (n) (hx : x ∈ closedBall 0 R) :
    ‖quot F d n t x‖ ≤ 2*C/d * 2^n := by
  rw [quot,slopeAt,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (step_pos b.pos _))]
  refine (mul_le_mul_of_nonneg_left ((norm_sub_le ..).trans
    (add_le_add (b.bound _ (b.add ht n) _ hx) (b.bound _ (b.base ht) _ hx)))
      (inv_pos.mpr (step_pos b.pos n)).le).trans_eq ?_
  rw [step,inv_div]
  ring

lemma incr_bound (ht : t ∈ closedBall a d) (n) (hx : x ∈ closedBall 0 R) :
    ‖incr F d n t x‖ ≤ (max 4 (6*C/d))^(n+1) := by
  rw [incr,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
  refine (mul_le_mul_of_nonneg_left ((norm_sub_le ..).trans
    (add_le_add (b.quot_bound ht (n+1) hx) (b.quot_bound ht n hx)))
      (by positivity)).trans ?_
  rw [show (2:ℝ)^n * (2*C/d * 2^(n+1) + 2*C/d * 2^n) = 4^n * (6*C/d) from by
    rw [show (4 : ℝ) = 2*2 from by norm_num,mul_pow,pow_succ]; ring,pow_succ]
  exact mul_le_mul (pow_le_pow_left₀ (by norm_num) (le_max_left ..) _)
    (le_max_right ..) (div_nonneg (mul_nonneg (by norm_num) b.nonneg) b.pos.le)
    (pow_nonneg (by positivity) _)

lemma incr_point (hx : x ∈ closedBall 0 R) :
    ∃ M, ∀ t ∈ closedBall a d, ∀ n, ‖incr F d n t x‖ ≤ M := by
  have hc : ContinuousOn (deriv (deriv fun t => F t x)) (closedBall a (2*d)) :=
    fun t ht => (((b.smooth _ hx _ ht).derivWithin (by simp : (1:ℕ∞ω)+1 ≤ ∞)).derivWithin
      (by decide : (0:ℕ∞ω)+1 ≤ 1)).continuousAt.continuousWithinAt
  obtain ⟨M,hM⟩ := (isCompact_closedBall ..).exists_bound_of_continuousOn hc
  exact ⟨2*M*d,fun _ ht => step_bound ht b.pos
    (fun u hu => (b.smooth x hx _ hu).of_le (by simp)) hM⟩

lemma limit (ht : t ∈ closedBall a d) (hx : x ∈ closedBall 0 R) :
    Tendsto (fun n => quot F d n t x) atTop (𝓝 (dt F t x)) :=
  ((b.smooth x hx _ (b.base ht)).differentiableAt (by simp)).hasDerivAt.tendsto_slope_zero.comp
    (step_limit b.pos)

end Box
end Corner.Variation
