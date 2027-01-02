module
public import Resonant.Inner.Roots

@[expose] public noncomputable section
namespace Corner.Inner
open Set Filter Topology Metric
open scoped Classical NNReal ContDiff
set_option autoImplicit false
set_option maxHeartbeats 500000
open MeasureTheory TopologicalSpace Physical Nonlinear Folds Reduce Crossing Away Isolate RankOne
open Directional Separation
open scoped RealInnerProductSpace
variable {N : ℕ} {B : Base N} {d : Data N} {D : Set (E N)} {U V : Family N}
  {φ g : Field N} {w v : X B} {χ : RealChart N} {H L A T p K P W M a b c r t s h x y : ℝ}
  {ι : Type} {R : Regime ι} {f : ι → RealPath N}

lemma tiny_scale {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {g : ι → Z}
    (hg : Cost R false g) (ha : 0 < a) (W : ℝ) :
    ∀ᶠ K : ℝ in atTop, ∀ᶠ i in R.l, ‖g i‖ * (R.h i)^K < a * (R.h i)^W := by
  have hh : Tendsto (fun k : ℝ => k - W) atTop atTop := tendsto_atTop_add_const_right _ (-W)
    tendsto_id |>.congr (fun k => (sub_eq_add_neg k W).symm)
  filter_upwards [hh.eventually (decay_of_cost hg)] with K hK
  filter_upwards [hK.norm.eventually (gt_mem_nhds (by simpa using ha)),R.pos] with i hi hp
  rw [norm_smul,Real.norm_of_nonneg (Real.rpow_nonneg hp.le _),Real.rpow_sub hp,
    div_mul_eq_mul_div,div_lt_iff₀ (by positivity)] at hi
  rwa [mul_comm]

lemma all_captured (s₀ : Source B R L A T p f) :
    ∃ K > (0:ℝ), ∀ᶠ z in (narrow R).l, Geometry ((f z.1).data 0) →
      Captures ((f z.1).data 0) ((f z.1).ref 0) ((f z.1).graph 0) (R.h z.1) z.2
        (timeH (R.h z.1) z.2 * R.h z.1^K) := by
  obtain ⟨r,hr⟩ := (tiny_scale s₀.controls.operator (by norm_num : (0:ℝ) < 1/2) 0).exists
  obtain ⟨W,hW,hs⟩ := ((eventually_ge_atTop T).and (tiny_waves s₀ r)).exists
  obtain ⟨K,hk,hK,hK'⟩ := ((eventually_gt_atTop (0:ℝ)).and ((eventually_ge_atTop r).and
    (tiny_scale s₀.controls.test one_pos W))).exists
  have ht : ∀ᶠ z in (during R p).l,
      Slice B ((f z.1).data 0) ((f z.1).ref 0) ((f z.1).graph 0) (R.h z.1) L T z.2 ∧
      ∀ x, |x| ≤ R.h z.1^W → ‖waveD B ((f z.1).graph 0) z.2 x‖ ≤ R.h z.1^r :=
    over_iff.mpr ((s₀.slices.and hs).mono fun _ hi _ hx => ⟨hi.1.self_of_nhds _ hx,hi.2 _ hx⟩)
  refine ⟨K,hk,?_⟩
  filter_upwards [(shrink R p).eventually ht,(narrow R).scale,hr,hK'] with z ht hh hr' h' hd
  rw [Real.rpow_zero,mul_one] at hr'
  rw [one_mul] at h'
  exact capture ht.1 hd (Real.rpow_nonneg hh.1.le _)
    (Real.rpow_le_rpow_of_exponent_ge hh.1 hh.2 hK)
    (Real.rpow_le_rpow_of_exponent_ge hh.1 hh.2 hW) hr' h'.le ht.2

end Corner.Inner
