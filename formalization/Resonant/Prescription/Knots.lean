module
public import Resonant.Prescription.Divide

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


def width (δ η : ℝ) := δ * Real.sqrt (max η 0)
def low (c η δ : ℝ) := c * δ - width δ η
def high (c η δ : ℝ) := c * δ + width δ η

structure Schedule (r c η δ : ℝ) : Prop where
  center : |c| ≤ 1
  kind : |η| ≤ 1
  pos : 0 < δ
  room : 2*δ < r

lemma width_zero (he : η ≤ 0) (δ : ℝ) : width δ η = 0 := by
  simp [width,max_eq_right he]

lemma width_sq (he : 0 ≤ η) (δ : ℝ) : width δ η ^ 2 = η*δ^2 := by
  rw [width,mul_pow,max_eq_left he,Real.sq_sqrt he,mul_comm]

lemma rad_mul (he : 0 ≤ η) (c δ t : ℝ) :
    rad c η δ t = (t - low c η δ)*(t - high c η δ) := by
  rw [rad,← width_sq he,low,high]
  ring

lemma rad_pos (he : η < 0) (hd : 0 < δ) (c t : ℝ) : 0 < rad c η δ t :=
  sub_pos.mpr ((mul_neg_of_neg_of_pos he (pow_pos hd _)).trans_le (sq_nonneg _))

namespace Schedule
variable (h : Schedule r c η δ)
include h

lemma center_lt : |c * δ| < r := by
  have := h.pos
  rw [abs_mul,abs_of_pos this]
  exact (mul_le_of_le_one_left this.le h.center).trans_lt (by linarith only [this,h.room])

lemma nonneg : 0 ≤ width δ η := mul_nonneg h.pos.le (Real.sqrt_nonneg _)

lemma width_le : width δ η ≤ δ :=
  mul_le_of_le_one_right h.pos.le (Real.sqrt_le_one.mpr
    (max_le ((le_abs_self _).trans h.kind) zero_le_one))

lemma inside (ht : t ∈ Icc (-1:ℝ) 1) : |c*δ + t*width δ η| < r := by
  refine (abs_add_le ..).trans_lt ?_
  rw [abs_mul,abs_mul,abs_of_pos h.pos,abs_of_nonneg h.nonneg]
  have h₁ := mul_le_of_le_one_left h.pos.le h.center
  have h₂ := (mul_le_of_le_one_left h.nonneg (abs_le.mpr ht)).trans h.width_le
  linarith only [h₁,h₂,h.room]

lemma left : |low c η δ| < r := by
  simpa [low,sub_eq_add_neg] using h.inside (left_mem_Icc.mpr (by norm_num))

lemma right : |high c η δ| < r := by
  simpa [high] using h.inside (right_mem_Icc.mpr (by norm_num))

lemma width_pos (he : 0 < η) : 0 < width δ η :=
  mul_pos h.pos (Real.sqrt_pos.mpr (lt_max_of_lt_left he))

lemma ordered (he : 0 < η) : low c η δ < high c η δ := by
  unfold low high
  linarith only [h.width_pos he]

end Schedule

def Encoded (f : Line) (a c η δ : ℝ) :=
  (η ≤ 0 → f (c*δ) = a^2*δ^2*η ∧ deriv f (c*δ) = 0) ∧
  (0 < η → f (low c η δ) = 0 ∧ f (high c η δ) = 0)

end Corner.Prescription
