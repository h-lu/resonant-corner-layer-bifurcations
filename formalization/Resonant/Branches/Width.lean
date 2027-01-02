module
public import Resonant.Branches.Gap

@[expose] public noncomputable section
namespace Corner.Turning
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
open scoped ContDiff
variable {f g : Line} {r d e c a b l u x y t : ℝ}


variable {η z : ℝ}

lemma relative (hd : 0 < d) (ha : 0 < a) (hx : 0 ≤ x) (he : e ≤ d^2/4)
    (hη : 4*e ≤ η*d^2) (hz : |z + d^2/2| ≤ e)
    (heq : d^2*a^2 = -2*z*x^2) : |x-a| ≤ η*a := by
  have hd' := sq_pos_of_pos hd
  have hl : d^2/2 ≤ -2*z := by linarith only [he,(abs_le.mp hz).2]
  have hx' : x^2 ≤ 2*a^2 := by
    apply le_of_mul_le_mul_left _ hd'
    linarith only [heq,mul_le_mul_of_nonneg_right hl (sq_nonneg x)]
  have he' := (abs_nonneg _).trans hz
  have ht : d^2 * |x^2 - a^2| ≤ (η*d^2)*a^2 := by
    calc
      _ = 2 * |z+d^2/2| * x^2 := by
        rw [← abs_of_pos hd',← abs_mul,abs_of_pos hd',mul_sub,heq,
          show d^2*x^2 - -2*z*x^2 = 2*(z+d^2/2)*x^2 by ring,
          abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),abs_of_nonneg (sq_nonneg x)]
      _ ≤ 2*e*(2*a^2) := mul_le_mul (by linarith) hx' (sq_nonneg _) (by positivity)
      _ = 4*e*a^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hη (sq_nonneg _)
  apply le_of_mul_le_mul_left _ (mul_pos hd' ha)
  rw [sq_sub_sq,abs_mul,abs_of_pos (add_pos_of_nonneg_of_pos hx ha)] at ht
  linarith only [ht,mul_nonneg (mul_nonneg hd'.le (abs_nonneg (x-a))) hx]

def halfWidth (f : Line) (b d : ℝ) := 2 * Real.sqrt (f b) / d

lemma width (h : Arc f r d e) (hp : Peak f r b) (hb : 0 < f b)
    (hx : |x| ≤ r) (he : f x = 0) (hη : 4*e ≤ η*d^2) :
    |(|x-b|) - halfWidth f b d| ≤ η * halfWidth f b d := by
  obtain ⟨z,hz,ht⟩ := taylor h.smooth hp.inside.le hx
  rw [hp.critical,he,mul_zero,sub_zero] at ht
  have hd := h.speed
  apply relative hd (by unfold halfWidth; positivity) (abs_nonneg _) h.small hη (h.curve z hz)
  rw [halfWidth,div_pow,mul_pow,Real.sq_sqrt hb.le,sq_abs,
    mul_div_cancel₀ _ (pow_ne_zero 2 hd.ne')]
  linarith

lemma ends (h : Shape f r d e) (hη : 4*e ≤ η*d^2)
    (hb : |b| < r) (hm : ∀ t : ℝ, |t| ≤ r → f t ≤ f b) (ha : 0 < f b) :
    let a := halfWidth f b d
    ∃ l u, GapEnds f r l u ∧ |l-b+a| ≤ η*a ∧ |u-b-a| ≤ η*a := by
  have hp := h.maximal hb (critical hb hm)
  obtain ⟨l,u,he,hl,hu⟩ := h.gap hp ha
  have hli := (abs_lt.mpr ⟨he.1,he.2.1.trans he.2.2.1⟩).le
  have hui := (abs_lt.mpr ⟨he.1.trans he.2.1,he.2.2.1⟩).le
  have hx := width h.toArc hp ha hli he.2.2.2.1 hη
  have hy := width h.toArc hp ha hui he.2.2.2.2.1 hη
  rw [abs_of_neg (sub_neg.mpr hl),show -(l-b) - halfWidth f b d = -(l-b + halfWidth f b d) by ring,abs_neg] at hx
  rw [abs_of_pos (sub_pos.mpr hu)] at hy
  exact ⟨l,u,he,hx,hy⟩

end Corner.Turning
