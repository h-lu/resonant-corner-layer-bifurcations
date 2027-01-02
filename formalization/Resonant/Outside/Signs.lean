module
public import Mathlib

/-! Quantitative algebra for the barriers at a single point.
Here t is the absolute unmodified gap, r the rounded modified gap,
e the correction to the mean, and G the squared gradient of the
modified gap. The bounds on D and E control the two bounded terms
in the Laplacian. -/
public noncomputable section
namespace Corner.Outside
open Set
set_option autoImplicit false
set_option maxHeartbeats 900000
variable {h r t e M D E G m a A : ℝ}

lemma size_bounds (ha : 0 < a) (he : |e| ≤ (a/4)*t) (ht : t ≤ 2*r) (hr : 0 ≤ r)
    (hA : a ≤ A) : A/2*r ≤ e+A*r ∧ e+A*r ≤ 2*A*r := by
  have h₁ := mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ a/4)
  have h₂ := mul_le_mul_of_nonneg_right hA hr
  obtain ⟨hl,hu⟩ := abs_le.mp he
  constructor <;> linarith

lemma low_sign (hh : 0 < h) (ht : 0 ≤ t) (hm : 0 < m) (hM : 0 < M)
    (ha : 0 < a) (ha' : a ≤ 1/16) (ham : 999*a ≤ m)
    (hs : 2*M*h ≤ a^2)
    (hr : h ≤ r) (hrt : t ≤ 2*r) (hru : r ≤ h+2*t)
    (he : |e| ≤ (a/4)*t) (hd : |D| ≤ M) (he' : |E| ≤ M) (hg : 0 ≤ G)
    (hnear : t ≤ h → m ≤ G) :
    -(h^3)*(D+a*(h^2*G/r^3+E))+(e+a*r)^2-t^2 ≤ 0 := by
  have hp := hh.trans_le hr
  obtain ⟨hl,hu⟩ := size_bounds ha he hrt hp.le le_rfl
  have hs1 : (e+a*r)^2 ≤ (2*a*(h+2*t))^2 := pow_le_pow_left₀
    ((by positivity : 0 ≤ a/2*r).trans hl)
      (hu.trans (mul_le_mul_of_nonneg_left hru (by positivity))) _
  have hD : -(D+a*E) ≤ 2*M := by
    have h₁ := (abs_le.mp hd).1
    have h₂ := mul_le_mul_of_nonneg_left (abs_le.mp he').1 ha.le
    nlinarith
  have hD' : -(h^3)*(D+a*E) ≤ a^2*h^2 := by
    linarith only [mul_le_mul_of_nonneg_left hD (pow_nonneg hh.le 3),
      mul_le_mul_of_nonneg_right hs (sq_nonneg h)]
  have hg' : 0 ≤ h^3 * a * (h^2*G/r^3) := by positivity
  rcases le_total t h with h₀ | h₀
  · have hbound : r ≤ 3*h := by linarith
    have hu' : (e+a*r)^2 ≤ (6*a*h)^2 := by
      apply hs1.trans
      exact pow_le_pow_left₀ (by positivity) (by nlinarith) _
    have hgain : m*h^2/27 ≤ h^3*(h^2*G/r^3) := by
      rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
      have h₁ := pow_le_pow_left₀ hp.le hbound 3
      linarith only [mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ m*h^2/27),
        mul_le_mul_of_nonneg_left (hnear h₀) (by positivity : 0 ≤ h^5)]
    have hA : (37:ℝ)*a^2*h^2 ≤ a*(m*h^2/27) := by
      have hstrong := ham
      linarith only [mul_le_mul_of_nonneg_right hstrong (by positivity : 0 ≤ a*h^2)]
    linarith only [hD',hu',mul_le_mul_of_nonneg_left hgain ha.le,hA,sq_nonneg t]
  · have hs2 : (e+a*r)^2 ≤ (6*a*t)^2 :=
      hs1.trans (pow_le_pow_left₀ (by positivity) (by nlinarith) _)
    have hs3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hh.le h₀ 2) (sq_nonneg a)
    have hs4 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha.le ha' 2) (sq_nonneg t)
    linarith only [hD',hs2,hs3,hs4,hg',sq_nonneg t]

lemma high_sign (hh : 0 < h) (hh' : h ≤ 1) (ht : 0 ≤ t) (hM : 0 < M)
    (ha : 0 < a) (ha' : a ≤ 1/16)
    (hr : h ≤ r) (hrt : t ≤ 2*r) (he : |e| ≤ (a/4)*t)
    (hd : |D| ≤ M) (he' : |E| ≤ M) (hg : G ≤ M) (hA : A = 32*(M+1)) :
    0 ≤ -(h^3)*(D+A*(h^2*G/r^3+E))+(e+A*r)^2-t^2 := by
  have hp := hh.trans_le hr
  have hAp : 0 < A := by linarith
  have hl := (size_bounds ha he hrt hp.le (show a ≤ A by linarith)).1
  have hs : (A/2*r)^2 ≤ (e+A*r)^2 := pow_le_pow_left₀ (by positivity) hl _
  have hD : D+A*E ≤ 2*A*M := by
    have h₁ := (abs_le.mp hd).2
    have h₂ := mul_le_mul_of_nonneg_left (abs_le.mp he').2 hAp.le
    nlinarith
  have hD' : h^3*(D+A*E) ≤ 2*A*M*h^2 := by
    linarith only [mul_le_mul_of_nonneg_left hD (pow_nonneg hh.le 3),
      mul_le_mul_of_nonneg_right hh' (by positivity : 0 ≤ 2*A*M*h^2)]
  have hG : h^3*(h^2*G/r^3) ≤ h^2*M := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hh.le hr 3)
      (by positivity : 0 ≤ h^2*M),mul_le_mul_of_nonneg_left hg (pow_nonneg hh.le 5)]
  have hc : 3*A*M+4 ≤ A^2/4 := by nlinarith
  have ht' := pow_le_pow_left₀ ht hrt 2
  have hr' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hh.le hr 2)
    (by positivity : 0 ≤ 3*A*M)
  linarith only [hs,hD',mul_le_mul_of_nonneg_left hG hAp.le,
    mul_le_mul_of_nonneg_right hc (sq_nonneg r),ht',hr']

end Corner.Outside
