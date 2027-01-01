module
public import Resonant.Common.Overlap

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


namespace Stage
variable (z₀ : Stage B)
abbrev margin (h g : ℝ) := Margin z₀.base z₀.ref h z₀.j g
abbrev frame (h g m : ℝ) := Frame z₀.base z₀.ref h z₀.j g m
abbrev unit (h : ℝ) (w : X B) := UnitAt z₀.base z₀.ref h z₀.j w
abbrev atTime (h : ℝ) := At z₀.base z₀.ref h

lemma use_unit {w : X B} (ht : z₀.unit h w) :
    Fixed (B := B) (z₀.pot h) (z₀.freq h) w ∧ pair B w w = 1 := by
  obtain ⟨hf,hn⟩ := ht
  refine ⟨?_,hn⟩
  unfold Fixed at hf
  rw [shared_resolver] at hf
  exact hf

lemma isolated {w : X B} (hm : z₀.margin h a) (hu : z₀.unit h w) :
    IsolatedLine (B := B) (z₀.pot h) (z₀.freq h) w (radius h a) :=
  z₀.line (at_margin hm hu.fixed hu.norm)

end Stage

open Mixed
variable {Z : ι → Stage B} {η : Type} {R' : Regime η} {π : η → ι} {τ : η → ℝ}
namespace Estimates
variable (h₀ : Estimates R Z L A) (hπ : Tendsto π R'.l R.l) (he : ∀ i, R'.h i = R.h (π i))
    (ht : Cost R' true τ)
include h₀ hπ he ht

lemma regular_at : ∀ᶠ i in R'.l, (Z (π i)).atTime (point R' τ i) := by
  filter_upwards [h₀.interval hπ he ht] with i hi
  obtain ⟨_,hg,h⟩ := hi
  exact hg _ h

omit ht in
lemma center : ∀ᶠ i in R'.l, ∃ w : X B, Center (Z (π i)).base (Z (π i)).ref
    (R'.h i) (Z (π i)).j L A w := by
  filter_upwards [hπ.eventually h₀.start] with i hi
  rw [he]
  exact hi

lemma margin : ∀ᶠ i in R'.l, (Z (π i)).margin (point R' τ i) (R'.h i^L) := by
  have hd := small ((h₀.pot_diff hπ he ht).smul (mul_time R')) L
    (show (0:ℝ) < 1/8 by norm_num)
  have hx := ((flat_zero ht).rexp.pow 2).eventually
    (Ici_mem_nhds (show 7/8 < (Real.exp 0)^2 by norm_num))
  filter_upwards [h₀.center hπ he,h₀.regular_at hπ he ht,hd,hx,
    small (h₀.val_flat hπ he ht) L (show (0:ℝ) < 1/8 by norm_num)] with i hi hr hd hx hl
  obtain ⟨_,hi⟩ := hi
  have hp := Real.rpow_pos_of_pos hi.reg.pos L
  rw [Real.norm_eq_abs] at hl
  rw [norm_smul,Real.norm_of_nonneg (sq_nonneg _),mul_comm] at hd
  exact ⟨hr,hp,hl.trans_le (by ring_nf; exact le_rfl),fun j hj =>
    neighbor_point hi.reg hr hp hx hd (hi.gap j hj)⟩

end Estimates

end Corner.Common
