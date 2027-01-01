module
public import Resonant.Common.Neighborhood
public import Resonant.Mixed.Drift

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

lemma recenter {τ : ι × ℝ → ℝ} (hτ : Cost (narrow R) true τ) :
    Tendsto (fun i : ι × ℝ => (i.1,τ i)) (narrow R).l (narrow R).l := by
  intro s hs
  obtain ⟨p,hp⟩ := (narrow_iff.mp (show ∀ᶠ i in (narrow R).l, i ∈ s from hs)).exists
  change ∀ᶠ i in (narrow R).l, (i.1,τ i) ∈ s
  filter_upwards [(shrink_fst R).eventually (boxes_iff.mp hp),hτ p] with i hi hτ
  exact hi _ hτ

lemma drift {f : ι → Line}
    (hf : Path (narrow R) Prod.snd false 1 (fun i => f i.1)) :
    Cost (narrow R) true (fun i => f i.1 i.2 - f i.1 0) := by
  apply flat_drift (f := fun i => f i.1) (narrow_var R)
  · intro τ hτ
    exact (recenter hτ).eventually hf.reg
  intro τ hτ
  exact pull (σ := fun i => (i.1,τ i)) (S := narrow R) hf.deriv.val (recenter hτ) (fun _ => rfl)

abbrev massAt (Z : ι → Stage B) (R : Regime ι) (i : ι) :=
  mass (Z i).base (Z i).ref (Z i).j (R.h i)

namespace Estimates
variable (h₀ : Estimates R Z L A)
include h₀

lemma potentials (n : ℕ) :
    Path (narrow R) Prod.snd false n (timed Z R Stage.pot) :=
  h₀.potential_path (R' := narrow R) (π := Prod.fst) (shrink_fst R)
    (fun _ => rfl) (narrow_var R) n

lemma vectors (n : ℕ) :
    Path (narrow R) Prod.snd false n (timed Z R Stage.vec) :=
  (h₀.moving.jets (h₀.potentials n)).2

lemma values (n : ℕ) :
    Path (narrow R) Prod.snd false n (timed Z R Stage.val) := by
  have he := (h₀.moving.jets (h₀.potentials n)).1
  apply (((Run.clock (flat_zero (narrow_var R)) n).pow 2).mul he).congr
  exact Eventually.of_forall fun i => Eventually.of_forall fun t => level_eq _ _ _ _

lemma inverses (n : ℕ) :
    Path (narrow R) Prod.snd false n (timed Z R Stage.inverse) := by
  have hp := h₀.potentials n
  have hg := hp.green (h₀.moving.jets hp).1 (h₀.vectors n) h₀.line
  apply (hg.smul ((Run.inv_clock (flat_zero (narrow_var R)) n).pow 2)).congr
  exact Eventually.of_forall fun i => Eventually.of_forall fun t => by
    dsimp only
    rw [inv_pow]
    exact (Z i.1).inverse_eq _

lemma errors (n : ℕ) :
    Path (narrow R) Prod.snd true n (timed Z R Stage.error) :=
  h₀.error_path (R' := narrow R) (π := Prod.fst) (shrink_fst R)
    (fun _ => rfl) (narrow_var R) n

lemma masses (n : ℕ) :
    Path (narrow R) Prod.snd false n (fun i => massAt Z R i.1) :=
  let hv := h₀.vectors n
  hv.pairing (hv.mul hv)

lemma relative_mass : Cost (narrow R) true
    (fun i => massAt Z R i.1 0 / cubic Z R i - 1) := by
  have hd := drift (f := massAt Z R) (h₀.masses 1)
  refine (cost_div (neg_cost hd) h₀.inverse_cubic).congr ?_
  filter_upwards [h₀.bounds.positive] with i hi
  change massAt Z R i.1 0 / cubic Z R i - 1 =
    -(cubic Z R i - massAt Z R i.1 0) / cubic Z R i
  field_simp
  ring

end Estimates

end Corner.Common
