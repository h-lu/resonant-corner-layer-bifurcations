module
public import Corner.Waves

/-! Two complex amplitudes, `12.2. On the open part of the homotopy the
imaginary part of each radial factor is positive. At the initial endpoint
we need the sharp norm formula, including the case of equal amplitudes. -/
public noncomputable section
namespace Corner
open Set
set_option autoImplicit false

namespace TwoPair

lemma norm_formula (B C : ℝ) (z : ℂ × ℂ) (hz : UnitPair z) :
    let a := cubicField B C z
    let p := ‖z.1 * z.2‖^2
    ‖a.1‖^2 + ‖a.2‖^2 = B^2 * (1 - 4 * p) + (B+C)^2 * p := by
  simp only [cubicField, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  unfold UnitPair at hz
  linear_combination
    (B^2 * (‖z.1‖^4 - ‖z.1‖^2 * ‖z.2‖^2 + ‖z.2‖^4 + ‖z.1‖^2 + ‖z.2‖^2 + 1)
    + (2*B*C+C^2) * ‖z.1‖^2 * ‖z.2‖^2) * hz

lemma nonzero (B C : ℝ) (hb : 0 < B) (hc : B+C ≠ 0)
    (z : ℂ × ℂ) (hz : UnitPair z) : cubicField B C z ≠ 0 := by
  intro he
  have h := norm_formula B C z hz
  simp only [he, Prod.fst_zero, Prod.snd_zero, norm_zero, zero_pow (by decide : 2 ≠ 0),
    zero_add, norm_mul, mul_pow] at h
  unfold UnitPair at hz
  have h₁ : 0 ≤ 1 - 4 * (‖z.1‖^2 * ‖z.2‖^2) := by
    nlinarith [congrArg (fun x : ℝ => x^2) hz, sq_nonneg (‖z.1‖^2 - ‖z.2‖^2)]
  rcases eq_or_lt_of_le (show 0 ≤ ‖z.1‖^2 * ‖z.2‖^2 by positivity) with h₂ | h₂
  · rw [← h₂] at h
    nlinarith [sq_pos_of_pos hb]
  · exact (ne_of_lt (add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg B) h₁)
      (mul_pos (sq_pos_of_ne_zero hc) h₂))) h

def pathFactor (t x : ℝ) : ℂ :=
  (((1-t)*x + t : ℝ) : ℂ) + (↑(t*(1-t)) : ℂ) * Complex.I

lemma pathFactor_ne {t : ℝ} (ht : 0 < t) (ht' : t < 1) (x : ℝ) :
    pathFactor t x ≠ 0 := by
  intro h
  have hi := congrArg Complex.im h
  simp [pathFactor] at hi
  exact (mul_pos ht (sub_pos.mpr ht')).ne' (mul_eq_zero.mpr hi)

def path (B C t : ℝ) (z : ℂ × ℂ) : ℂ × ℂ :=
  (z.1 * pathFactor t (B*‖z.1‖^2+C*‖z.2‖^2), z.2 * pathFactor t (B*‖z.2‖^2+C*‖z.1‖^2))

lemma path_zero (B C : ℝ) (z : ℂ × ℂ) : path B C 0 z = cubicField B C z := by
  simp [path, pathFactor, cubicField]

lemma path_one (B C : ℝ) (z : ℂ × ℂ) : path B C 1 z = z := by
  simp [path, pathFactor]

end TwoPair

open TwoPair in
/-- `12.2, (12.1). Degree one even when the interaction changes sign. -/
theorem twoPairDegree (B C : ℝ) (hb : 0 < B) (hc : B+C ≠ 0) :
    CubicDegree B C := by
  refine ⟨norm_formula B C, path B C, ?_, fun z hz =>
    ⟨path_zero B C z, path_one B C z, fun t ht => ?_⟩⟩
  · apply Continuous.continuousOn
    unfold Function.uncurry path pathFactor
    fun_prop
  · rcases ht with ⟨ht,ht'⟩
    rcases ht.eq_or_lt with rfl | ht
    · rw [path_zero]
      exact nonzero B C hb hc z hz
    rcases ht'.eq_or_lt with rfl | ht'
    · rw [path_one]
      exact fun he => by simp [UnitPair, he] at hz
    intro he
    have h₁ := (mul_eq_zero.mp (congrArg Prod.fst he)).resolve_right (pathFactor_ne ht ht' _)
    have h₂ := (mul_eq_zero.mp (congrArg Prod.snd he)).resolve_right (pathFactor_ne ht ht' _)
    simp [UnitPair, h₁, h₂] at hz

end Corner
