module
public import Resonant.Common.Orient
public import Resonant.RankOne.RealSequence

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

abbrev current (R : Regime ι) (i : ι × ℝ) := timeH (R.h i.1) i.2

abbrev now {Y : Type} (Z : ι → Stage B) (R : Regime ι) (f : Stage B → ℝ → Y) :=
  fun i : ι × ℝ => f (Z i.1) (current R i)

abbrev cubic (Z : ι → Stage B) (R : Regime ι) := fun i => moment (now Z R Stage.vec i)

abbrev lin (Z : ι → Stage B) (R : Regime ι) := fun i => pair B (now Z R Stage.vec i)

def inputs (Z : ι → Stage B) (R : Regime ι) (K : ℝ) (i : ι × ℝ) : ScalarModel.Param (X B) :=
  params (Z i.1).base (Z i.1).ref (Z i.1).j (R.h i.1) (R.h i.1^K) i.2

def width (R : Regime ι) (K : ℝ) (i : ι × ℝ) := (R.h i.1^K)^5

def span (Z : ι → Stage B) (R : Regime ι) (K : ℝ) (i : ι × ℝ) :=
  cubic Z R i * width R K i

abbrev ControlAt (R : Regime ι) (Z : ι → Stage B) (K : ℝ) :=
  Morse.Rates (narrow R) (ScalarModel.form (X B)) (inputs Z R K) (width R K) (span Z R K)

abbrev SizeAt (R : Regime ι) (Z : ι → Stage B) (K : ℝ) :=
  RankOne.Size (narrow R) (4*K) (now Z R Stage.inverse) (now Z R Stage.vec) (now Z R Stage.error)

namespace Estimates
variable (h₀ : Estimates R Z L A)
include h₀

lemma frames : ∀ᶠ i in (narrow R).l,
    (Z i.1).frame (current R i) (R.h i.1^L) (R.h i.1^A) :=
  h₀.frame (R' := narrow R) (π := Prod.fst) (shrink_fst R) (fun _ => rfl) (narrow_var R)

lemma line :
    FamilyLine (narrow R) (now Z R Stage.pot) (now Z R Stage.freq) (now Z R Stage.vec)
      (fun i => radius (current R i) (R.h i.1^L)) :=
  h₀.family (R' := narrow R) (π := Prod.fst) (shrink_fst R) (fun _ => rfl) (narrow_var R)
    (h₀.frames.mono fun _ hi => hi.unit)

lemma inverse : Cost (narrow R) false (now Z R Stage.inverse) := by
  have he := from_move (flat_zero (narrow_var R)) (inv_sq (move (flat_zero (narrow_var R))))
  exact (h₀.line.green_cost.smul he).congr
    (Eventually.of_forall fun i => (Z i.1).inverse_eq _)

lemma inverse_cubic : Cost (narrow R) false (fun i => (cubic Z R i)⁻¹) := by
  apply Cost.of_le ((inv_power (narrow R) A).mul_left (Cost.const _ (2:ℝ)))
  filter_upwards [h₀.frames] with i hi
  have he : 0 < R.h i.1 ^ A := hi.pos
  have hh : R.h i.1 ^ A / 2 < cubic Z R i := hi.lower
  have hpos : 0 < cubic Z R i := hi.oriented.2
  rw [Real.norm_of_nonneg (inv_pos.mpr hpos).le]
  change _ ≤ ‖2 * (R.h i.1 ^ A)⁻¹‖
  refine (one_div _).symm.le.trans ((one_div_le_one_div_of_le (half_pos he) hh.le).trans ?_)
  exact (show 1 / (R.h i.1 ^ A / 2) = 2 * (R.h i.1 ^ A)⁻¹ by field_simp).le.trans
    (le_abs_self _)

lemma bounds :
    ScalarModel.Bounds (A := X B) (narrow R) (cubic Z R) (now Z R Stage.val)
      (now Z R Stage.inverse) (now Z R Stage.vec) (now Z R Stage.error) (lin Z R) := by
  have hv := h₀.line.vec
  exact ⟨h₀.frames.mono fun _ hi => hi.oriented.2,pair_right hv (hv.mul hv),h₀.inverse_cubic,
    h₀.val_flat (R' := narrow R) (π := Prod.fst) (shrink_fst R) (fun _ => rfl) (narrow_var R),
    h₀.inverse,hv,
    (h₀.error_path (R' := narrow R) (π := Prod.fst) (shrink_fst R) (fun _ => rfl)
      (narrow_var R) 0).val,dual_cost (Y := X B) (pair B) hv⟩

lemma powers : ∀ᶠ K : ℝ in atTop, ControlAt R Z K ∧ SizeAt R Z K := by
  have he := h₀.bounds
  obtain ⟨b,hb⟩ := eventually_atTop.mp (choose_size he.operator he.vec he.residual)
  filter_upwards [he.shrinks,eventually_ge_atTop (b/4)] with K hk h
  exact ⟨he.rates ((narrow R).pos.mono fun _ hi => Real.rpow_pos_of_pos hi K)
    (Cost.power (narrow R) K) (inv_power (narrow R) K) hk,hb _ (by linarith)⟩

end Estimates

end Corner.Common
