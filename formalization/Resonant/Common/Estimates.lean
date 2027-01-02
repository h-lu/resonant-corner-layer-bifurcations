module
public import Resonant.Common.Stage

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
variable {Z : ι → Stage B} {τ : ι × ℝ → ℝ}
abbrev track (Z : ι → Stage B) (R : Regime ι) {Y : Type} (f : Stage B → ℝ → Y) :=
  fun i t => f (Z i) (timeH (R.h i) t)

structure Estimates (R : Regime ι) (Z : ι → Stage B) (L A : ℝ) : Prop where
  regular : ∀ᶠ i in R.l, ∃ ε, Interval (Z i).base (Z i).ref ε ∧
    ∀ t : ℝ, |t| ≤ R.h i → timeH (R.h i) t ∈ Ioo 0 ε
  mean : Cost R false (fun i => (Z i).mean)
  ref : ∀ j : ℕ, Cost (boxes R 1) false (fun i =>
    iteratedDeriv j (track Z R Stage.refValue i.1) i.2)
  err : ∀ j : ℕ, Cost (boxes R 1) true (fun i =>
    iteratedDeriv j (track Z R Stage.error i.1) i.2)
  start : ∀ᶠ i in R.l, ∃ w, Center (Z i).base (Z i).ref (R.h i) (Z i).j L A w
  tiny : Cost R true (fun i => (Z i).val (R.h i))

lemma fallback {Y : Type} [NormedAddCommGroup Y] {g : ι × ℝ → Y}
    (hg : Cost (boxes R 1) flat g) {η : Type} {R' : Regime η} {π : η → ι} {t : η → ℝ}
    (hπ : Tendsto π R'.l R.l) (he : ∀ i, R'.h i = R.h (π i)) (ht : Cost R' true t) :
    Cost R' flat (fun i => g (π i,t i)) := by
  apply pull hg _ he
  intro s hs
  change ∀ᶠ i in R'.l, (π i,t i) ∈ s
  filter_upwards [hπ.eventually (boxes_iff.mp (show ∀ᶠ x in (boxes R 1).l, x ∈ s from hs)),
      ht 1] with i hi hx
  rw [he i,Real.norm_eq_abs] at hx
  exact hi _ hx

variable {η : Type} {R' : Regime η} {π : η → ι} {t₀ : η → ℝ}
namespace Estimates
variable (h₀ : Estimates R Z L A) (hπ : Tendsto π R'.l R.l) (he : ∀ i, R'.h i = R.h (π i))
    (ht : Cost R' true t₀)
include h₀ hπ he ht

lemma interval :
    ∀ᶠ i in R'.l, ∃ ε, Interval (Z (π i)).base (Z (π i)).ref ε ∧
      point R' t₀ i ∈ Ioo 0 ε := by
  filter_upwards [hπ.eventually h₀.regular,ht 1] with i hi hx
  obtain ⟨ε,hs,hg⟩ := hi
  rw [Real.norm_eq_abs,Real.rpow_one,he] at hx
  exact ⟨ε,hs,by rw [point,he];exact hg _ hx⟩

lemma error_path (n : ℕ) :
    Path R' t₀ true n (track (Z ∘ π) R' Stage.error) := by
  apply Run.via_levels
  · filter_upwards [h₀.interval hπ he ht] with i hi
    obtain ⟨ε,hg,h⟩ := hi
    exact (err_smooth hg h).comp (f := timeH (R'.h i)) (t₀ i) (time_smooth _).contDiffAt
  intro j _
  refine (fallback (h₀.err j) hπ he ht).congr ?_
  exact Eventually.of_forall fun i => by unfold track; simp only [he,Function.comp_apply]

lemma ref_path (n : ℕ) :
    Path R' t₀ false n (track (Z ∘ π) R' Stage.refValue) := by
  apply Run.via_levels
  · filter_upwards [h₀.interval hπ he ht] with i hi
    obtain ⟨ε,hg,h⟩ := hi
    exact (LogBounds.ref_repr hg h).smooth.comp (f := timeH (R'.h i)) (t₀ i) (time_smooth _).contDiffAt
  intro j _
  refine (fallback (h₀.ref j) hπ he ht).congr ?_
  exact Eventually.of_forall fun i => by unfold track; simp only [he,Function.comp_apply]

end Estimates

end Corner.Common
