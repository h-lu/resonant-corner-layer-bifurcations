module
public import Resonant.Common.Curvature
public import Resonant.Mixed.Curved

@[expose] public noncomputable section
namespace Corner.Common
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
open scoped ContDiff
open MeasureTheory TopologicalSpace Physical Outside Nonlinear Folds Reduce Crossing Away Isolate RankOne
open scoped RealInnerProductSpace
variable {N : ℕ} {d : Data N} {B : Base N} {x y z : E N} {D : Set (E N)} {U V : Family N}
  {v : Normal} {p u w : Field N} {i j k n M : ℕ} {a b c h r s t L A C θ K T β ε : ℝ}
  {ι κ : Type} {R : Regime ι} {H : ℕ → ℝ} {I : ℕ → ℕ} {σ : ι → ℝ} {flat : Bool}


open Mixed Corner.Germ
variable {Z : ι → Stage B}

lemma shrink_boxes {P : ι → ℝ → Prop} :
    (∀ᶠ i in (narrow R).l, P i.1 i.2) ↔
    ∀ᶠ s : ℝ in atTop, ∀ᶠ i in R.l, ∀ t : ℝ, |t| ≤ R.h i^s → P i t := Iff.rfl

lemma small_profiles (hs : SizeAt R Z K) (L : ℝ) :
    ∀ᶠ T : ℝ in atTop, ∀ᶠ i in (narrow R).l, ∀ x : ℝ, |x| ≤ R.h i.1^T →
      ‖profile (Z i.1).base (Z i.1).ref (Z i.1).j (current R i) ((R.h i.1^K)^4) x‖ <
        R.h i.1^L/8 := by
  have hg := Isolate.small (RankOne.Size.wave_cost hs) L (show (0:ℝ) < 1/8 by norm_num)
  filter_upwards [narrow_iff.mp hg] with T ht
  filter_upwards [boxes_iff.mp ht,(narrow R).pos] with i hi hp x hx
  change 0 < R.h i.1 at hp
  rw [← to_power hp,div_eq_inv_mul]
  have hh := hi x hx
  rw [one_div] at hh
  exact hh

def heightAt (Z : ι → Stage B) (R : Regime ι) (K : ℝ) (i : ι × ℝ) :=
  RankOne.height (Z i.1).base (Z i.1).ref (Z i.1).j (R.h i.1) ((R.h i.1^K)^4) i.2

namespace Estimates
variable (h₀ : Estimates R Z L A)
include h₀

lemma tests (hr : ControlAt R Z K) :
    ∀ᶠ T : ℝ in atTop, ∀ᶠ i in (narrow R).l, Tested (Z i.1).base (Z i.1).ref (Z i.1).j
      (R.h i.1) (R.h i.1^K) (R.h i.1^T) i.2 := by
  refine Morse.Rates.strips hr ScalarModel.f_reg ScalarModel.f_axis
    (g := heightAt Z R K) ?_
  filter_upwards [(Morse.Rates.direct_zero hr).eventually ScalarModel.W_split,
    (shrink_fst (narrow R)).eventually h₀.bounds.positive,(narrow (narrow R)).pos] with i hw hm hp
  exact height_eq (B := (Z i.1.1).base) (U := (Z i.1.1).ref) (i := (Z i.1.1).j)
    (H₀ := R.h i.1.1) (t := i.1.2) (x := i.2) (Real.rpow_pos_of_pos hp K) hm hw

lemma smooth (K : ℝ) :
    ∀ᶠ i in (narrow R).l, RankOne.Regular (Z i.1).base (Z i.1).ref (Z i.1).j
      (R.h i.1) (R.h i.1^K) i.2 :=
  (h₀.param 0 K).reg.and (h₀.stretch_path 0 K).reg

lemma larger (hs : SizeAt R Z K) :
    ∀ᶠ T : ℝ in atTop, ∀ᶠ i in (narrow R).l,
      (Z i.1).frame (current R i) (R.h i.1^L) (R.h i.1^A) ∧ ∀ x : ℝ, |x| ≤ R.h i.1^T →
        Valid (Z i.1).base (Z i.1).ref (Z i.1).j (current R i) (R.h i.1^(4*K)) x := by
  filter_upwards [narrow_iff.mp (RankOne.Size.valid hs)] with T ht
  exact h₀.frames.and (boxes_iff.mp ht)

end Estimates

end Corner.Common
