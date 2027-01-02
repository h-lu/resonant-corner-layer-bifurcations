module
public import Resonant.Locality.Singleton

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


def correlation (B : Base N) (f φ ψ : Field N) :=
  pair B (sample B ψ) (sample B (f*φ))

def overlap (T : Set (E N)) (φ ψ : Field N) := ∫ x in T, φ x * ψ x

variable {L : ℝ} {I : ι → ℕ}
namespace Aligned
variable (H : Aligned R v B B' D U V F G S a L I α β Y W)
include H

lemma symm : Aligned R v B' B D V U G F S a L I β α W Y :=
  ⟨H.bridge.symm,H.along,H.small,H.order,H.event.mono fun _ hi => ⟨hi.1.symm,hi.2.symm⟩⟩

lemma left : Wave R v B D U F S a α Y :=
  ⟨H.bridge.left,H.along,H.event.mono fun _ hi => ⟨hi.1.left.low,hi.2.1⟩⟩

lemma right : Wave R v B' D V G S a β W := H.symm.left

lemma close : Cost R true (fun i => α i - β i) := by
  intro K
  filter_upwards [H.event,H.bridge.nearby H.along H.small K] with i hi he
  exact he _ _ _ hi.1.left.ord hi.1.right.ord (min_le_of_left_le hi.1.left.low)

lemma onto (hf : SliceCut B.d D b c f) (hf' : SliceCut B'.d D b c f) (hK : 0 < r) :
    ∀ᶠ i in R.l, 1 - 2*R.h i^r ≤ (correlation B' f (Y i) (W i))^2 := by
  filter_upwards [H.event,H.bridge.quasi H.left hf (hf'.support H.bridge.right.label) (L+r+1),
    R.scale,R.zero.eventually (Iic_mem_nhds (by norm_num : (0:ℝ) < 1/4))]
    with i hi hq hp ht
  have hh := Real.rpow_le_one hp.1.le hp.2 H.order.le
  refine hi.1.right.projection hq hi.2.2 hp.1 (by linarith)
    (Real.rpow_le_one hp.1.le hp.2 hK.le) hi.1.close ?_
  rw [Real.rpow_add_one hp.1.ne',Real.rpow_add hp.1,div_mul_eq_mul_div,div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left ht (by have := hp.1; positivity)

lemma almost (hf : SliceCut B.d D b c f) (hf' : SliceCut B'.d D b c f) (K : ℝ) :
    ∀ᶠ i in R.l, 1 - |correlation B' f (Y i) (W i)| ≤ R.h i^K := by
  let r := max K 0 + 1
  filter_upwards [H.onto hf hf' (by unfold r; positivity : 0 < r),R.pos,
    R.zero.eventually (Iic_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with i hi hp ht
  have hh : 2*R.h i ^ r ≤ R.h i ^ K := by
    unfold r
    rw [Real.rpow_add_one hp.ne',mul_left_comm]
    change R.h i ≤ 1/2 at ht
    exact (mul_le_of_le_one_right (Real.rpow_nonneg hp.le _) (by linarith)).trans
      (Real.rpow_le_rpow_of_exponent_ge hp (by linarith) (le_max_left ..))
  let p := correlation B' f (Y i) (W i)
  rcases le_total 1 |p| with h|h
  · exact (sub_nonpos.mpr h).trans (Real.rpow_nonneg hp.le _)
  have he := pow_le_of_le_one (abs_nonneg _) h (by decide : (2:ℕ) ≠ 0)
  rw [sq_abs] at he
  exact sub_le_comm.mp ((sub_le_sub_left hh _).trans (hi.trans he))

end Aligned

end Corner.Locality
