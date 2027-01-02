module
public import Resonant.Travel.Ordered
public import Resonant.Locality.Distance

@[expose] public noncomputable section
namespace Corner.Travel
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 440000
open Physical Outside Nonlinear Folds Reduce Away Locality RankOne Mobile
variable {N : ℕ} {d e : Data N} {x y z : E N} {u w f g φ ψ : Field N}
  {U V : Refs N} {S : Set (Data N)} {v : Normal} {δ : Line}
  {i j k n : ℕ} {a b c h r s t L K C ε : ℝ}
  {ι : Type} {R : Regime ι} {B B' : ι → Base N} {D T T' : ι → Set (E N)}
  {F G : ι → Family N} {Y W : ι → Field N} {α β : ι → ℝ} {I : ι → ℕ}

structure Joined (R : Regime ι) (v : Normal) (S : Set (Data N)) (U V : Refs N)
    (a : ℝ) (δ : Line) (B B' : ι → Base N) (D : ι → Set (E N)) (F G : ι → Family N)
    (r : ℝ) (f : Field N) (L : ℝ) (I : ι → ℕ) (α β : ι → ℝ) (Y W : ι → Field N) : Prop where
  link : Link R v S U V a δ B B' D F G r f
  order : 0 < L
  event : ∀ᶠ m in R.l,
    Both (B m).d (B' m).d (R.h m) (F m (R.h m)) (G m (R.h m)) a L (I m) (α m) (β m) ∧
    Mode (B m).d (R.h m) (F m (R.h m)) (α m) (Y m) ∧
    Mode (B' m).d (R.h m) (G m (R.h m)) (β m) (W m)

namespace Joined
variable (H : Joined R v S U V a δ B B' D F G r f L I α β Y W)
include H

lemma symm : Joined R v S V U a δ B' B D G F r f L I β α W Y :=
  ⟨H.link.symm,H.order,H.event.mono fun _ hi => ⟨hi.1.symm,hi.2.symm⟩⟩

lemma left : LowMode R v S U a δ B D F α Y :=
  ⟨H.link.left,H.event.mono fun _ hi => ⟨hi.1.left.low,hi.2.1⟩⟩

lemma right : LowMode R v S V a δ B' D G β W := H.symm.left

lemma close : Cost R true (fun i => α i - β i) := by
  intro K
  filter_upwards [H.event,H.link.nearby K] with i hi he
  exact he _ _ _ hi.1.left.ord hi.1.right.ord (min_le_of_left_le hi.1.left.low)

lemma onto (hK : 0 < s) :
    ∀ᶠ i in R.l, 1 - 2*R.h i^s ≤ (correlation (B' i) f (Y i) (W i))^2 := by
  filter_upwards [H.event,H.link.quasi H.left (L+s+1),
    R.scale,R.zero.eventually (Iic_mem_nhds (by norm_num : (0:ℝ) < 1/4))]
    with i hi hq hp ht
  have hh := Real.rpow_le_one hp.1.le hp.2 H.order.le
  refine hi.1.right.projection hq hi.2.2 hp.1 (by linarith)
    (Real.rpow_le_one hp.1.le hp.2 hK.le) hi.1.close ?_
  rw [Real.rpow_add_one hp.1.ne',Real.rpow_add hp.1,div_mul_eq_mul_div,div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left ht (by have := hp.1; positivity)

lemma almost (K : ℝ) :
    ∀ᶠ i in R.l, 1 - |correlation (B' i) f (Y i) (W i)| ≤ R.h i^K := by
  let r := max K 0 + 1
  filter_upwards [H.onto (by unfold r; positivity : 0 < r),R.pos,
    R.zero.eventually (Iic_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with i hi hp ht
  have hh : 2*R.h i ^ r ≤ R.h i ^ K := by
    unfold r
    rw [Real.rpow_add_one hp.ne',mul_left_comm]
    change R.h i ≤ 1/2 at ht
    exact (mul_le_of_le_one_right (Real.rpow_nonneg hp.le _) (by linarith)).trans
      (Real.rpow_le_rpow_of_exponent_ge hp (by linarith) (le_max_left ..))
  let p := correlation (B' i) f (Y i) (W i)
  rcases le_total 1 |p| with h|h
  · exact (sub_nonpos.mpr h).trans (Real.rpow_nonneg hp.le _)
  have he := pow_le_of_le_one (abs_nonneg _) h (by decide : (2:ℕ) ≠ 0)
  rw [sq_abs] at he
  exact sub_le_comm.mp ((sub_le_sub_left hh _).trans (hi.trans he))

end Joined

end Corner.Travel
