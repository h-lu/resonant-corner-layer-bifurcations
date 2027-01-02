module
public import Resonant.Prescription.Symmetry

@[expose] public noncomputable section
namespace Corner.Prescription
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 550000
open scoped ContDiff
open MeasureTheory TopologicalSpace Turning
open scoped RealInnerProductSpace
variable {N : ℕ} {d : Data N} {D : Set (E N)} {p : Pulses N}
  {i j n k M : ℕ} {a b c ρ r s t x y z H δ η ε L A B R T K θ σ : ℝ}
  {v : Normal} {U V : Family N} {f g m w : Line} {χ : ScalarChart N} {P : Chart N}
  {ι : Type} {l : Filter ι}


def loss (a : ℝ) := (1+a^2)/a
def accuracy (a ε : ℝ) := (1 + a + 3*loss a)*ε

lemma loss_pos (ha : 0 < a) : 0 < loss a := by unfold loss; positivity

lemma accuracy_le (ha : 0 < a) (he : 0 ≤ ε) : ε ≤ accuracy a ε := by
  unfold accuracy
  exact le_mul_of_one_le_left he (by linarith [loss_pos ha])

lemma sqrt_error (ha : 0 < a) (hs : 0 < s) (hk : 0 < K)
    (he : |s - 1| ≤ ε) (he' : ε ≤ 1) (hK : |K - a^2| ≤ ε/2) :
    |Real.sqrt s * Real.sqrt K - a| ≤ loss a * ε := by
  have hh : |s*K - a^2| ≤ (1+a^2)*ε := by
    rw [show s*K - a^2 = s*(K-a^2)+(s-1)*a^2 by ring]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul,abs_mul,abs_of_pos hs,abs_of_nonneg (sq_nonneg a)]
    have hu : s ≤ 2 := by linarith only [he', (abs_le.mp he).2]
    exact (add_le_add (mul_le_mul hu hK (abs_nonneg _) two_pos.le)
      (mul_le_mul_of_nonneg_right he (sq_nonneg a))).trans_eq (by ring)
  let w := Real.sqrt s * Real.sqrt K
  have heq : w^2 = s*K := by rw [show w = _ from rfl,mul_pow,Real.sq_sqrt hs.le,Real.sq_sqrt hk.le]
  have hw : 0 ≤ w := by unfold w; positivity
  apply le_of_mul_le_mul_right _ ha
  have hb : |w-a| * a ≤ |w-a| * |w+a| := by
    exact mul_le_mul_of_nonneg_left ((le_add_of_nonneg_left hw).trans (le_abs_self _))
      (abs_nonneg _)
  rw [← abs_mul,mul_comm (w-a),← sq_sub_sq,heq] at hb
  refine hb.trans (hh.trans_eq ?_)
  unfold loss
  field_simp

lemma price (ha : 0 < a) (he : 0 ≤ ε) (he' : ε ≤ 1) (hb : 0 < b)
    (hd : |b-a| ≤ loss a * ε) (hx : |y-2*(b*x)| ≤ ε*|b*x|) :
    |y-2*a*x| ≤ accuracy a ε * |x| := by
  have hL := loss_pos ha
  have hb' : b ≤ a + loss a := by
    linarith only [hd,le_abs_self (b-a),mul_le_of_le_one_right hL.le he']
  rw [show y-2*a*x = (y-2*(b*x)) + 2*(b-a)*x by ring]
  refine (abs_add_le ..).trans ((add_le_add_left hx _).trans ?_)
  rw [abs_mul,abs_of_pos hb,abs_mul,abs_mul,abs_of_pos (two_pos : (0:ℝ) < 2),← mul_assoc,← add_mul]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg x)
  unfold accuracy
  linarith only [he,mul_le_mul_of_nonneg_left hb' he,hd]

end Corner.Prescription
