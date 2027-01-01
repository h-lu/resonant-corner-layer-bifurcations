module
public import Resonant.Locality.Overlap

@[expose] public noncomputable section
namespace Corner.Locality
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
open scoped ContDiff
open MeasureTheory TopologicalSpace Physical Outside Nonlinear Folds Reduce Away
open scoped RealInnerProductSpace
variable {N : ℕ} {d e : Data N} {B B' : Base N} {x y z : E N} {D Ω T : Set (E N)} {U V F G : Family N}
  {v : Normal} {u w f g φ ψ : Field N} {i j k n : ℕ} {a b c h r s t : ℝ}
  {ι : Type} {R : Regime ι} {S : Set ℝ} {α β : ι → ℝ} {Y W : ι → Field N} {p q : ι → X B}


def choice (T : Set (E N)) (Y W : ι → Field N) := fun i => overlapSign T (Y i) (W i)

lemma sign_abs (T : Set (E N)) (u w : Field N) : |overlapSign T u w| = 1 := by
  rw [overlapSign]
  split <;> simp

lemma sign_cost (R : Regime ι) (T : Set (E N)) (Y W : ι → Field N) :
    Cost R false (choice T Y W) :=
  Cost.of_le (Rate.const R zero_le_one) (Eventually.of_forall fun _ => (sign_abs ..).le)

lemma positive_sign (h : 1 - |a| ≤ 1/4) (he : |a-overlap T u w| ≤ 1/4) :
    0 < overlapSign T u w * overlap T u w ∧ overlapSign T u w * a = |a| := by
  rw [overlapSign]
  change 0 < (if overlap T u w < 0 then -1 else (1:ℝ)) * _ ∧ _
  unfold overlap at *
  split
  · rename_i hh
    rw [abs_of_nonpos (by
      by_contra! hp
      rw [abs_of_pos hp] at h
      linarith [(abs_le.mp he).2] : a ≤ 0)]
    exact ⟨by linarith,neg_one_mul _⟩
  rename_i hh
  have hp : 0 ≤ a := by
    by_contra! hn
    rw [abs_of_neg hn] at h
    linarith [(abs_le.mp he).1]
  rw [abs_of_nonneg hp] at h ⊢
  exact ⟨by linarith [(abs_le.mp he).2],one_mul _⟩

variable {L : ℝ} {I : ι → ℕ}
namespace Aligned
variable (H : Aligned R v B B' D U V F G S a L I α β Y W)
include H

lemma orientation (hf : SliceCut B.d D b c f) (hf' : SliceCut B'.d D b c f) :
    ∀ᶠ i in R.l, let σ := choice (band B'.d D b) Y W i
                 0 < σ * overlap (band B'.d D b) (Y i) (W i) ∧
                  σ * correlation B' f (Y i) (W i) = |correlation B' f (Y i) (W i)| := by
  filter_upwards [H.almost hf hf' 1,H.overlap_flat hf hf' 1,R.zero.eventually (Iic_mem_nhds
    (by norm_num : (0:ℝ) < 1/4))] with i hi he hp
  rw [Real.rpow_one] at hi he
  exact positive_sign (hi.trans hp) (he.trans hp)

end Aligned

end Corner.Locality
