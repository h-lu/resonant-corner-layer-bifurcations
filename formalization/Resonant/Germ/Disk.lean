module
public import Resonant.Germ.Parity

@[expose] public noncomputable section
namespace Corner.Germ
open Set Filter Topology Metric
open scoped Classical NNReal ENNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]


variable {f : E × ℝ → ℝ} {r : ℝ} {a : E → Series} {x : E} {z : ℂ}

structure Expansion (f : E × ℝ → ℝ) where
  r : ℝ
  pos : 0 < r
  coeff : E → Series
  regular : AnalyticAt ℝ coeff 0
  agree : ∀ᶠ z in 𝓝 (0 : E × ℝ), eval id (coeff z.1) (z.2/r) = f z

def expansionOf (hf : AnalyticAt ℝ f 0) : Expansion f :=
  let h := extend hf
  ⟨h.choose,h.choose_spec.1,h.choose_spec.2.choose,h.choose_spec.2.choose_spec.1,
    h.choose_spec.2.choose_spec.2⟩

namespace Expansion
variable (e : Expansion f)

def level (x : E) (z : ℂ) := eval id (e.coeff x) (z / (e.r:ℂ))
def odd (x : E) (z : ℂ) :=
  eval (fun k => 2*k+1) (e.coeff x) (z / (e.r:ℂ)^2) / (2*(e.r:ℂ))
def even (x : E) (z : ℂ) :=
  eval (fun k => 2*k+2) (e.coeff x) (z / (e.r:ℂ)^2) / (e.r:ℂ)^2
def realOdd (x : E) (t : ℝ) :=
  (eval (fun k => 2*k+1) (e.coeff x) (t / e.r^2) : ℝ) / (2*e.r)

lemma small (hz : ‖z‖ < e.r) : ‖z / (e.r:ℂ)‖ < 1 := by
  rw [norm_div,Complex.norm_real,Real.norm_of_nonneg e.pos.le]
  exact (div_lt_one e.pos).mpr hz

lemma sq_small (hz : ‖z‖ < e.r^2) : ‖z / (e.r:ℂ)^2‖ < 1 := by
  rw [norm_div,norm_pow,Complex.norm_real,Real.norm_of_nonneg e.pos.le]
  exact (div_lt_one (pow_pos e.pos _)).mpr hz

lemma level_hol (x : E) (hz : ‖z‖ < e.r) : AnalyticAt ℂ (e.level x) z :=
  (analytic id _ (e.small hz)).comp
    (f := fun y => y / (e.r:ℂ)) (analyticAt_id.div analyticAt_const
      (Complex.ofReal_ne_zero.mpr e.pos.ne'))

lemma level_star (x : E) (hz : ‖z‖ < e.r) :
    e.level x (star z) = star (e.level x z) := by
  rw [level,level,← star_eval _ _ (e.small hz),star_div₀]
  simp

lemma level_real : ∀ᶠ y in 𝓝 (0 : E × ℝ), e.level y.1 y.2 = (f y : ℂ) := by
  filter_upwards [e.agree,scale_small e.r] with y hy hs
  rw [level,← Complex.ofReal_div,real_eval _ _ hs,hy]

lemma split (x : E) (hz : ‖z‖ < e.r) :
    e.level x z = e.level x 0 + 2*z*e.odd x (z^2) + z^2*e.even x (z^2) := by
  have hr := Complex.ofReal_ne_zero.mpr e.pos.ne'
  rw [level,level,zero_div,at_zero,parity_tail _ (e.small hz),odd,even,div_pow,id_eq]
  field_simp

lemma quotients (x : E) (hz : ‖z‖ < e.r^2) :
    AnalyticAt ℂ (e.odd x) z ∧ AnalyticAt ℂ (e.even x) z ∧
      e.odd x (star z) = star (e.odd x z) ∧ e.even x (star z) = star (e.even x z) := by
  have hr := Complex.ofReal_ne_zero.mpr e.pos.ne'
  have ht : AnalyticAt ℂ (fun y => y / (e.r:ℂ)^2) z :=
    analyticAt_id.div analyticAt_const (pow_ne_zero _ hr)
  have ha (ν : ℕ → ℕ) := (analytic ν (e.coeff x) (e.sq_small hz)).comp
    (f := fun y => y / (e.r:ℂ)^2) ht
  refine ⟨(ha (fun k => 2*k+1)).div analyticAt_const (mul_ne_zero two_ne_zero hr),
    (ha (fun k => 2*k+2)).div analyticAt_const (pow_ne_zero 2 hr),?_,?_⟩
  · rw [odd,odd,star_div₀,← star_eval _ _ (e.sq_small hz)]
    simp [star_div₀,star_pow]
  · rw [even,even,star_div₀,← star_eval _ _ (e.sq_small hz)]
    simp [star_div₀,star_pow]

lemma odd_cast (x : E) {t : ℝ} (ht : |t| < e.r^2) :
    e.odd x (t : ℂ) = (e.realOdd x t : ℂ) := by
  have hh : ‖t / e.r^2‖ < 1 := by
    rw [norm_div,Real.norm_of_nonneg (sq_nonneg _),Real.norm_eq_abs]
    exact (div_lt_one (pow_pos e.pos _)).mpr ht
  simp only [realOdd,odd,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_ofNat,
    ← real_eval _ _ hh,Complex.ofReal_pow]

lemma regularLevel : AnalyticAt ℝ (Function.uncurry e.level) 0 := by
  have hd : AnalyticAt ℝ (fun z : E × ℂ => z.2 / (e.r:ℂ)) 0 :=
    analyticAt_snd.div analyticAt_const (Complex.ofReal_ne_zero.mpr e.pos.ne')
  exact joint id (e.regular.comp (f := Prod.fst) (x := (0:E × ℂ)) analyticAt_fst)
    hd (by simp)

lemma regularOdd : AnalyticAt ℝ (Function.uncurry e.realOdd) 0 := by
  have hd : AnalyticAt ℝ (fun z : E × ℝ => z.2 / e.r^2) 0 :=
    analyticAt_snd.div analyticAt_const (pow_ne_zero _ e.pos.ne')
  exact (joint (fun k => 2*k+1) (e.regular.comp (f := Prod.fst) (x := (0:E × ℝ)) analyticAt_fst)
    hd (by simp)).div analyticAt_const (mul_ne_zero two_ne_zero e.pos.ne')
end Expansion

end Corner.Germ
