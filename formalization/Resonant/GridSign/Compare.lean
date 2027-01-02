module
public import Resonant.GridSign.Cross

@[expose] public noncomputable section
namespace Corner.GridSign
open Set Filter Topology MeasureTheory
open scoped Classical ContDiff
set_option autoImplicit false
set_option maxHeartbeats 420000
open Centers (admissible)
open ModeRank (level grid Listed)
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {n m i j k : ℕ} {σ τ : Bool} {z : ℤ × ℤ}
  {h ρ a b c t u x y r s A C K D R ε : ℝ}

def shift (v : Normal) (M : Cylinder) := avg (betaZero v M)

lemma formula (hv : Calibrated v) (M : Cylinder) (h : ℝ) (n m : ℕ) :
    waveCompare v M h n m = (h*rad M.ρ n m - Real.sqrt v.a) *
      (h*rad M.ρ n m + Real.sqrt v.a) + h*shift v M := by
  rw [mul_comm (_ - _) (_ + _),← sq_sub_sq,mul_pow,square,Real.sq_sqrt hv.a_pos.le]
  unfold shift waveCompare meridianK
  ring

lemma near (ha : 0 < A) (hh : 0 < h) (hx : 0 ≤ x) (hb : |x-A| ≤ D*h)
    (ht : D*h ≤ 1) (hc : (D*(2*A+1)+|b|)*h ≤ c) :
    |(x-A)*(x+A)+h*b| ≤ c := by
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_pos hh,abs_of_pos (show 0 < x+A by positivity)]
  have hu := mul_le_mul hb (show x+A ≤ 2*A+1 by linarith [(abs_le.mp hb).2])
    (by positivity) ((abs_nonneg _).trans hb)
  linarith

lemma negative (ha : 0 < A) (hh : 0 < h) (hx : 0 ≤ x) (hk : 0 < K)
    (hb : K*A = |b|+2) (hc : C*h ≤ 1)
    (he : |u - ((x-A)*(x+A)+h*b)| ≤ C*h^2) (hu : x ≤ A-K*h) :
    u < 0 := by
  have hi : K*h*A ≤ (A-x)*(x+A) :=
    mul_le_mul (by linarith) (by linarith) ha.le (by nlinarith)
  have hl := mul_le_mul_of_nonneg_right (le_abs_self b) hh.le
  linarith [(abs_le.mp he).2, mul_le_mul_of_nonneg_right hc hh.le,congrArg (· * h) hb]

lemma positive (ha : 0 < A) (hh : 0 < h) (hx : 0 ≤ x) (hk : 0 < K)
    (hb : K*A = |b|+2) (hc : C*h ≤ 1)
    (he : |u - ((x-A)*(x+A)+h*b)| ≤ C*h^2) (hu : A+K*h ≤ x) :
    0 < u := by
  have hi : K*h*A ≤ (x-A)*(x+A) :=
    mul_le_mul (by linarith) (by linarith) ha.le (by nlinarith)
  have hl := mul_le_mul_of_nonneg_right (neg_le_abs b) hh.le
  linarith [(abs_le.mp he).1, mul_le_mul_of_nonneg_right hc hh.le,congrArg (· * h) hb]

end Corner.GridSign
