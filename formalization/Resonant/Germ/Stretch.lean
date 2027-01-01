module
public import Resonant.Germ.Ratio

@[expose] public noncomputable section
namespace Corner.Germ
open Set Filter Topology Metric
open scoped Classical NNReal ENNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]


open scoped ContDiff
variable {f : E × ℝ → ℝ} {s r y : ℝ} {z : ℂ} {p : E}
namespace Expansion
variable (e : Expansion f)

def extended (p : E) (s : ℝ) (z : ℂ) := (s:ℂ)*e.level p (z/s)
def real (f : E × ℝ → ℝ) (p : E) (s y : ℝ) := s*f (p,y/s)
def D (p : E) (s : ℝ) (v : ℂ) := e.odd p (v / (s:ℂ)^2)
def Q (p : E) (s : ℝ) (v : ℂ) := e.even p (v / (s:ℂ)^2) / (s:ℂ)

lemma inside (hs : 0 < s) (hr : r ≤ s*e.r) (hz : ‖z‖ < r) :
    ‖z / (s:ℂ)‖ < e.r := by
  rw [norm_div,Complex.norm_real,Real.norm_of_nonneg hs.le,div_lt_iff₀ hs,mul_comm]
  exact hz.trans_le hr

lemma inside_sq (hs : 0 < s) (hr : r ≤ s*e.r) (hr' : 0 < r) (hz : ‖z‖ < r^2) :
    ‖z / (s:ℂ)^2‖ < e.r^2 := by
  rw [norm_div,norm_pow,Complex.norm_real,Real.norm_of_nonneg hs.le,div_lt_iff₀
    (pow_pos hs 2),mul_comm,← mul_pow]
  exact hz.trans_le (pow_le_pow_left₀ hr'.le hr _)

lemma extended_real (h : e.level p (↑(y/s : ℝ) : ℂ) = (f (p,y/s) : ℂ)) :
    e.extended p s y = (real f p s y : ℂ) := by
  rw [extended,real,Complex.ofReal_mul,← h,Complex.ofReal_div]

lemma extended_hol (p : E) (hs : 0 < s) (hr : r ≤ s*e.r) (hz : ‖z‖ < r) :
    AnalyticAt ℂ (e.extended p s) z ∧ e.extended p s (star z) = star (e.extended p s z) := by
  have h := e.inside hs hr hz
  refine ⟨analyticAt_const.mul ((e.level_hol p h).comp (f := fun z => z/(s:ℂ))
    (analyticAt_id.div analyticAt_const (Complex.ofReal_ne_zero.mpr hs.ne'))),?_⟩
  rw [extended,extended,star_mul,← e.level_star p h,star_div₀]
  simp [mul_comm]

lemma extended_zero (h : e.level p 0 = 0) : e.extended p s 0 = 0 := by
  rw [extended,zero_div,h,mul_zero]

lemma split_at (h : e.level p 0 = 0) (hs : 0 < s) (hr : r ≤ s*e.r) (hz : ‖z‖ < r) :
    e.extended p s z = 2*z*e.D p s (z^2) + z^2*e.Q p s (z^2) := by
  have hn := Complex.ofReal_ne_zero.mpr hs.ne'
  rw [extended,e.split p (e.inside hs hr hz),h,zero_add,D,Q,div_pow]
  field_simp

lemma quotients_at (p : E) (hs : 0 < s) (hr : r ≤ s*e.r) (hr' : 0 < r) (hz : ‖z‖ < r^2) :
    AnalyticAt ℂ (e.D p s) z ∧ AnalyticAt ℂ (e.Q p s) z ∧
    e.D p s (star z) = star (e.D p s z) ∧ e.Q p s (star z) = star (e.Q p s z) := by
  obtain ⟨ho,he,ho',he'⟩ := e.quotients p (e.inside_sq hs hr hr' hz)
  have hn := Complex.ofReal_ne_zero.mpr hs.ne'
  have hd : AnalyticAt ℂ (fun z => z/(s:ℂ)^2) z :=
    analyticAt_id.div analyticAt_const (pow_ne_zero _ hn)
  exact ⟨ho.comp (f := fun z => z/(s:ℂ)^2) hd,(he.comp (f := fun z => z/(s:ℂ)^2) hd).div analyticAt_const hn,
    by rw [D,D,← ho',star_div₀]; simp [star_pow],
    by rw [Q,Q,star_div₀,← he',star_div₀]; simp [star_pow]⟩
end Expansion

end Corner.Germ
