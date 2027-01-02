module
public import Resonant.Common.Margin
public import Resonant.Away.Branch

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


open Mixed
variable {Z : ι → Stage B} {η : Type} {R' : Regime η} {π : η → ι} {τ : η → ℝ}
namespace Estimates
variable (h₀ : Estimates R Z L A) (hπ : Tendsto π R'.l R.l) (he : ∀ i, R'.h i = R.h (π i))
    (ht : Cost R' true τ)
include h₀ hπ he ht

lemma family {Y : η → X B} (hu : ∀ᶠ i in R'.l, (Z (π i)).unit (point R' τ i) (Y i)) :
    FamilyLine R' (fun i => (Z (π i)).pot (point R' τ i))
      (fun i => (Z (π i)).freq (point R' τ i)) Y
      (fun i => radius (point R' τ i) (R'.h i^L)) :=
  ⟨((h₀.margin hπ he ht).and hu).mono fun i hi => (Z (π i)).isolated hi.1 hi.2,
    (h₀.potential_path hπ he ht 0).val,(h₀.freq_flat hπ he ht).bounded,
    radius_cost (flat_zero ht) L⟩

lemma frame : ∀ᶠ i in R'.l, (Z (π i)).frame (point R' τ i) (R'.h i^L) (R'.h i^A) := by
  obtain ⟨Y,hY⟩ := select_eventually (h₀.center hπ he)
  have hs : ∀ᶠ i in R'.l, ∃ w : X B, (Z (π i)).unit (point R' τ i) w ∧
      0 ≤ pair B (Y i) w := by
    filter_upwards [h₀.regular_at hπ he ht] with i hi
    exact orient hi _ (Y i)
  obtain ⟨W,hW⟩ := select_eventually hs
  have hz : Cost R' true (fun _ => (0:ℝ)) := Cost.zero _ _
  have hz' : ∀ᶠ i in R'.l, (Z (π i)).unit (point R' (fun _ => 0) i) (Y i) := by
    filter_upwards [hY] with i hi
    rw [point,time_zero]
    exact hi.unit
  have hline := h₀.family hπ he hz hz'
  have haf := h₀.freq_flat hπ he hz
  have hv : ∀ᶠ i in R'.l, Fixed (B := B) ((Z (π i)).pot (point R' τ i))
      ((Z (π i)).freq (point R' τ i)) (W i) ∧ pair B (W i) (W i) = 1 ∧
      0 ≤ pair B (Y i) (W i) := by
    filter_upwards [hW] with i hi
    have hu := (Z (π i)).use_unit hi.1
    exact ⟨hu.1,hu.2,hi.2⟩
  have heq (i : η) : point R' (fun _ => 0) i = R'.h i := time_zero _
  simp only [heq] at hline haf
  have hw := align hline haf (h₀.freq_flat hπ he ht) (h₀.pot_diff hπ he ht) hv
  have hm := moment_change hline.vec hw
  filter_upwards [h₀.margin hπ he ht,hW,hY,small hm A (show (0:ℝ) < 1/2 by norm_num)]
    with i h ht hy hh
  have hq := Real.rpow_pos_of_pos hy.reg.pos A
  have hc : R'.h i^A ≤ moment (Y i) := hy.moment
  rw [Real.norm_eq_abs] at hh
  have hl : R'.h i^A / 2 < moment (W i) := by linarith only [hc,(abs_lt.mp hh).1]
  have he' := vector_eq (B := (Z (π i)).base) h (v := W i) ⟨ht.1,(half_pos hq).trans hl⟩
  exact ⟨h,he'.symm ▸ ht.1,by rw [he']; exact hl,hq⟩

end Estimates

end Corner.Common
