module
public import Resonant.MeanSpec.Selection

@[expose] public noncomputable section
namespace Corner.MeanSpec
open Set Filter Topology Metric MeasureTheory TopologicalSpace Physical Outside
open Nonlinear Folds Reduce Away Locality MeanZoom
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 440000
variable {N : ℕ} {d : Data N} {B : Base N} {x y z : E N}
  {D Ω T : Set (E N)} {S : Set (Field N)} {U V : Family N}
  {v : Normal} {u w f g φ ψ p q : Field N} {i j k n : ℕ} {a b c h r s t L K : ℝ}
  {ι : Type} {R : Regime ι} {α β : ι → ℝ} {Y W F G P Q : ι → Field N}
  {Λ : Refs N} {A : Corner.Jets N} {δ : Line} {I : ι → ℕ}
variable (H : Aligned R v B S D Λ a δ P Q F G L I α β Y W)
include H
lemma Aligned.symm : Aligned R v B S D Λ a δ Q P G F L I β α W Y :=
  ⟨H.bridge.symm,H.order,H.event.mono fun _ hi => ⟨hi.1.symm,hi.2.symm⟩⟩

lemma Aligned.left : Wave R v B S D Λ a δ P F α Y :=
  ⟨H.bridge.left,H.event.mono fun _ hi => ⟨hi.1.left.low,hi.2.1⟩⟩

lemma Aligned.right : Wave R v B S D Λ a δ Q G β W := H.symm.left

lemma Aligned.close : Cost R true (fun i => α i - β i) := by
  intro K
  filter_upwards [H.event,H.bridge.nearby K] with i hi he
  exact he _ _ _ hi.1.left.ord hi.1.right.ord (min_le_of_left_le hi.1.left.low)

lemma Aligned.onto (hK : 0 < r) :
    ∀ᶠ i in R.l, 1 - 2*R.h i^r ≤ (pair B (sample B (W i)) (sample B (Y i)))^2 := by
  filter_upwards [H.event,H.bridge.quasi H.left (L+r+1),
    R.scale,R.zero.eventually (Iic_mem_nhds (by norm_num : (0:ℝ) < 1/4))]
    with i hi hq hp ht
  have hh := Real.rpow_le_one hp.1.le hp.2 H.order.le
  refine hi.1.right.projection (G := adjustedField B Q G i) hq hi.2.2 hp.1 (by linarith)
    (Real.rpow_le_one hp.1.le hp.2 hK.le) hi.1.close ?_
  rw [Real.rpow_add_one hp.1.ne',Real.rpow_add hp.1,div_mul_eq_mul_div,div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left ht (by have := hp.1; positivity)

lemma Aligned.almost (K : ℝ) :
    ∀ᶠ i in R.l, 1 - |pair B (sample B (W i)) (sample B (Y i))| ≤ R.h i^K := by
  let r := max K 0 + 1
  filter_upwards [H.onto (by unfold r; positivity : 0 < r),R.pos,
    R.zero.eventually (Iic_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with i hi hp ht
  have hh : 2*R.h i ^ r ≤ R.h i ^ K := by
    unfold r
    rw [Real.rpow_add_one hp.ne',mul_left_comm]
    change R.h i ≤ 1/2 at ht
    exact (mul_le_of_le_one_right (Real.rpow_nonneg hp.le _) (by linarith)).trans
      (Real.rpow_le_rpow_of_exponent_ge hp (by linarith) (le_max_left ..))
  let p := pair B (sample B (W i)) (sample B (Y i))
  rcases le_total 1 |p| with h|h
  · exact (sub_nonpos.mpr h).trans (Real.rpow_nonneg hp.le _)
  have he := pow_le_of_le_one (abs_nonneg _) h (by decide : (2:ℕ) ≠ 0)
  rw [sq_abs] at he
  exact sub_le_comm.mp ((sub_le_sub_left hh _).trans (hi.trans he))



end Corner.MeanSpec
