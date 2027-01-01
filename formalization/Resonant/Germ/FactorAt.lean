module
public import Resonant.Germ.Stretch

@[expose] public noncomputable section
namespace Corner.Germ
open Set Filter Topology Metric
open scoped Classical NNReal ENNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]


open scoped ContDiff
variable {f : E × ℝ → ℝ} {s r m a : ℝ} {p : E} {g : E → ℝ}
namespace Expansion
variable (e : Expansion f)

def factor (g : E → ℝ) (p : E) := e.realOdd p (-g p)
def scale (g : E → ℝ) (p : E) := (e.factor g p ^ 2)⁻¹

lemma factor_reg (hg : ContDiffAt ℝ ω g 0) (hz : g 0 = 0) :
    ContDiffAt ℝ ω (e.factor g) 0 := by
  refine ContDiffAt.comp (g := Function.uncurry e.realOdd) (f := fun p => (p,-g p))
    0 ?_ (contDiffAt_id.prodMk hg.neg)
  rw [hz,neg_zero]
  exact e.regularOdd.contDiffAt

lemma factor_one (h : ∀ᶠ t in 𝓝 (0:ℝ), f (0,t) = 2*t) (hz : g 0 = 0) :
    e.factor g 0 = 1 := by rw [factor,hz,neg_zero,(e.initial h).2]

lemma scale_one (h : ∀ᶠ t in 𝓝 (0:ℝ), f (0,t) = 2*t) (hz : g 0 = 0) :
    e.scale g 0 = 1 := by rw [scale,e.factor_one h hz,one_pow,inv_one]

lemma scale_reg (h : ∀ᶠ t in 𝓝 (0:ℝ), f (0,t) = 2*t)
    (hg : ContDiffAt ℝ ω g 0) (hz : g 0 = 0) : ContDiffAt ℝ ω (e.scale g) 0 :=
  ((e.factor_reg hg hz).pow 2).inv (by rw [e.factor_one h hz,one_pow]; exact one_ne_zero)

lemma factor_pos (h : ∀ᶠ t in 𝓝 (0:ℝ), f (0,t) = 2*t)
    (hg : ContDiffAt ℝ ω g 0) (hz : g 0 = 0) :
    ∀ᶠ p in 𝓝 (0:E), 0 < e.factor g p :=
  (e.factor_reg hg hz).continuousAt.eventually
    (lt_mem_nhds (show 0 < e.factor g 0 by rw [e.factor_one h hz]; exact one_pos))

lemma scale_pos (hp : 0 < e.factor g p) : 0 < e.scale g p :=
  inv_pos.mpr (pow_pos hp 2)

lemma factor_at (p : E) (hs : 0 < s) (hr : r ≤ s*e.r) (hr' : 0 < r)
    (hm : m = s^2*g p) (h₀ : |m| < r^2/2) :
    e.D p s (-(m:ℂ)) = (e.factor g p : ℂ) := by
  have hd : -(m:ℂ)/(s:ℂ)^2 = ↑(-g p) := by
    rw [hm,Complex.ofReal_neg,Complex.ofReal_mul,Complex.ofReal_pow]
    have hn := Complex.ofReal_ne_zero.mpr hs.ne'
    field_simp
  have ht := e.inside_sq hs hr hr' (z := -(m:ℂ)) (by
    simpa using h₀.trans (half_lt_self (sq_pos_of_pos hr')))
  rw [hd,Complex.norm_real,Real.norm_eq_abs] at ht
  rw [D,hd,factor,e.odd_cast p ht]

lemma scale_at (hp : 0 < e.factor g p) (hs : 0 < s) (hr : r ≤ s*e.r)
    (hr' : 0 < r) (hm : m = s^2*g p) (h₀ : |m| < r^2/2) :
    0 < (e.D p s (-(m:ℂ))).re ∧ (e.scale g p : ℂ) * (e.D p s (-(m:ℂ)))^2 = 1 := by
  rw [e.factor_at p hs hr hr' hm h₀,Complex.ofReal_re,scale,Complex.ofReal_inv,Complex.ofReal_pow]
  exact ⟨hp,inv_mul_cancel₀ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hp.ne'))⟩
end Expansion

end Corner.Germ
