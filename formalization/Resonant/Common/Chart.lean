module
public import Resonant.Common.Motion
public import Resonant.Mixed.Curvature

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

abbrev path (Z : ι → Stage B) (R : Regime ι) (K : ℝ) (i : ι) : ℝ → ScalarModel.Param (X B) :=
  params (Z i).base (Z i).ref (Z i).j (R.h i) (R.h i^K)

abbrev stretch (Z : ι → Stage B) (R : Regime ι) (K : ℝ) (i : ι) :=
  spanY (Z i).base (Z i).ref (Z i).j (R.h i) (R.h i^K)

abbrev eigen (Z : ι → Stage B) (R : Regime ι) (i : ι) :=
  value (Z i).base (Z i).ref (R.h i) (Z i).j

namespace Estimates
variable (h₀ : Estimates R Z L A)
include h₀

lemma params_path (n : ℕ) (K : ℝ) :
    Inputs (narrow R) Prod.snd n (fun i _ => R.h i.1^K) (fun i => massAt Z R i.1)
      (timed Z R Stage.val) (timed Z R Stage.inverse) (timed Z R Stage.vec)
      (timed Z R Stage.error) (fun i t => pair B (timed Z R Stage.vec i t)) :=
  ⟨Run.fixed (Cost.power (narrow R) K),Run.fixed (inv_power (narrow R) K),h₀.masses n,
    (h₀.masses n).inv (h₀.frames.mono fun _ hi => hi.oriented.2.ne') h₀.inverse_cubic,
    h₀.values n,h₀.inverses n,h₀.vectors n,h₀.errors n,
    (h₀.vectors n).clm (W := X B →L[ℝ] ℝ) (pair B)⟩

lemma param (n : ℕ) (K : ℝ) : Path (narrow R) Prod.snd false n
    (fun i => path Z R K i.1) := (h₀.params_path n K).params

lemma stretch_path (n : ℕ) (K : ℝ) :
    Path (narrow R) Prod.snd false n (fun i => stretch Z R K i.1) :=
  (h₀.params_path n K).span

lemma span_pos (K : ℝ) : ∀ᶠ i in (narrow R).l, 0 < stretch Z R K i.1 i.2 := by
  filter_upwards [h₀.frames,(narrow R).pos] with i hi hh
  exact mul_pos hi.oriented.2 (pow_pos (Real.rpow_pos_of_pos hh K) _)

lemma recover (K : ℝ) : ∀ᶠ i in (narrow R).l, ∀ᶠ t in 𝓝 i.2,
    stretch Z R K i.1 t * (path Z R K i.1 t).2 = eigen Z R i.1 t := by
  filter_upwards [h₀.span_pos K,(h₀.stretch_path 0 K).reg] with i hi hr
  filter_upwards [hr.continuousAt.eventually_ne hi.ne'] with t ht
  exact mul_div_cancel₀ (eigen Z R i.1 t) ht

lemma speed_diff : Cost (narrow R) true (fun i =>
    (deriv (eigen Z R i.1) 0)^2 - (deriv (eigen Z R i.1) i.2)^2) := by
  have hv := (h₀.values 2).deriv
  have hx := drift (f := fun i => deriv (eigen Z R i)) hv
  have ht := hv.val
  have hc := ht.sub hx.bounded
  apply ((neg_cost hx).mul (hc.add ht)).congr
  exact Eventually.of_forall fun i => by
    change _ = -(_-_) * (deriv (eigen Z R i.1) i.2 - _ + deriv (eigen Z R i.1) i.2)
    ring

lemma fading : Cost (Corner.Germ.powers (narrow R)) true
    (fun i => inputs Z R i.1 i.2) := h₀.bounds.params_flat

end Estimates

end Corner.Common
