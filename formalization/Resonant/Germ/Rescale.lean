module
public import Resonant.Germ.Orientation
public import Mathlib.Analysis.Convex.Deriv

@[expose] public noncomputable section
namespace Corner.Germ
open Set Filter Topology Metric
open scoped Classical NNReal ENNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]


open scoped ContDiff
variable {f : E × ℝ → ℝ} {p : E} {x y a s r : ℝ}

lemma rescale_strict {h g : ℝ → ℝ} (ha : 0 < a) (hs : 0 < s)
    (hc : StrictConvexOn ℝ (Icc (-r/a) (r/a)) g)
    (he : ∀ x : ℝ, |x| ≤ r → h x = s*g (x/a)) :
    StrictConvexOn ℝ (Icc (-r) r) h := by
  have hi (u : ℝ) (hu : u ∈ Icc (-r) r) : u/a ∈ Icc (-r/a) (r/a) :=
    ⟨div_le_div_of_nonneg_right hu.1 ha.le,div_le_div_of_nonneg_right hu.2 ha.le⟩
  refine ⟨convex_Icc _ _,?_⟩
  intro u hu v hv hne b c hb hc' hbc
  have hw := convex_Icc (-r) r hu hv hb.le hc'.le hbc
  have hk := hc.2 (hi u hu) (hi v hv)
    (mt (div_left_inj₀ ha.ne').mp hne) hb hc' hbc
  rw [he _ (abs_le.mpr hw),he u (abs_le.mpr hu),he v (abs_le.mpr hv)]
  simp only [smul_eq_mul] at hk ⊢
  rw [add_div, mul_div_assoc, mul_div_assoc, show b*(s*g (u/a)) + c*(s*g (v/a)) =
    s*(b*g (u/a)+c*g (v/a)) by ring]
  exact mul_lt_mul_of_pos_left hk hs

namespace Morse
variable (m : Morse f)

def out (p : E) (a s x : ℝ) := s*m.Y (p,x/a)
def back (p : E) (a s y : ℝ) := a*m.X (p,y/s)
def bottom (p : E) (s : ℝ) := s^2*m.value p
def center (p : E) (a : ℝ) := a*m.c p

structure Direct (m : Morse f) (z : E × ℝ) : Prop where
  smooth : ContDiffAt ℝ ω f z
  convex : 0 < dx (dx f) z
  coord : ContDiffAt ℝ ω m.Y z
  pos : 0 < dx m.Y z
  height : f z = m.value z.1 + m.Y z ^ 2
  left : m.X (z.1,m.Y z) = z.2

lemma direct (hf : ContDiffAt ℝ ω f 0) (ha : ∀ᶠ t in 𝓝 (0:ℝ), f (0,t) = t^2) :
    ∀ᶠ z in 𝓝 (0:E × ℝ), m.Direct z := by
  filter_upwards [hf.eventually (by simp),convex_near hf ha,m.analytic.eventually (by simp),
    m.orientation,m.square,m.inv.left] with z h₁ h₂ h₃ h₄ h₅ h₆
  exact ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩

variable {m}
lemma Direct.derivative (h : m.Direct (p,x/a)) (ha : 0 < a) (hs : 0 < s) :
    0 < deriv (m.out p a s) x := by
  have hy : HasDerivAt (fun t => m.Y (p,t)) (dx m.Y (p,x/a)) (x/a) :=
    ((x_smooth h.coord).differentiableAt (by simp)).hasDerivAt
  exact ((hy.comp x ((hasDerivAt_id' x).div_const a)).const_mul s).deriv.symm ▸
    (mul_pos hs (mul_pos h.pos (div_pos one_pos ha)))

lemma Direct.recover (h : m.Direct (p,x/a)) (ha : 0 < a) (hs : 0 < s) :
    m.back p a s (m.out p a s x) = x := by
  rw [back,out,mul_div_cancel_left₀ _ hs.ne',h.left,mul_div_cancel₀ _ ha.ne']

lemma Direct.square (h : m.Direct (p,x/a)) :
    s^2 * f (p,x/a) = m.bottom p s + m.out p a s x ^ 2 := by
  rw [bottom,out,h.height,mul_add,mul_pow]

end Morse

end Corner.Germ
