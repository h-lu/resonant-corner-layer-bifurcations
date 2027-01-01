module
public import Resonant.Directional.Indexed

@[expose] public noncomputable section
namespace Corner.Separation
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
open scoped ContDiff
open Physical Nonlinear Folds Reduce Crossing Away Isolate RankOne
variable {ι : Type} {R : Regime ι} {n k : ℕ}
  {N : ℕ} {B : Base N} {U : Family N} {χ : RealChart N} {f : ι → RealPath N}
  {H t h K T β p L A₀ δ : ℝ}
open Directional Corner.Germ
variable {P W : ℝ}

lemma shrink (R : Regime ι) (p : ℝ) : Tendsto id (narrow R).l (during R p).l := by
  intro S hs
  apply narrow_iff.mpr
  filter_upwards [eventually_ge_atTop p] with P hP
  apply boxes_iff.mpr
  have he : ∀ᶠ z in (during R p).l, z ∈ S := hs
  filter_upwards [R.scale,over_iff.mp he] with i hi ht t h
  exact ht t (abs_le.mp (h.trans (Real.rpow_le_rpow_of_exponent_ge hi.1 hi.2 hP)))

lemma shorter (R : Regime ι) (p : ℝ) {σ : ι × ℝ → ℝ} (h : Cost (narrow R) true σ) :
    Tendsto (fun z => (z.1,σ z)) (narrow R).l (during R p).l := by
  intro S hs
  have he : ∀ᶠ z in (during R p).l, z ∈ S := hs
  change ∀ᶠ z in (narrow R).l, (z.1,σ z) ∈ S
  filter_upwards [(shrink_fst R).eventually (over_iff.mp he),h p] with z hz hi
  exact hz _ (abs_le.mp hi)

lemma changed {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {g : ι → ℝ → ℝ → Y} (h : Tame R p 1 g) :
    Cost (narrow R) true (fun i => g i.1 0 i.2 - g i.1 0 0) := by
  apply flat_drift (f := fun i => g i.1 0) (narrow_var R)
  · intro σ hσ
    have hr : ∀ᶠ z in (during R p).l, ContDiffAt ℝ ∞ (g z.1 0) z.2 :=
      over_iff.mpr (h.reg.mono fun _ hi => hi.self_of_nhds)
    exact (shorter R p hσ).eventually hr
  · intro σ hσ
    exact RankOne.pull h.next.base.val (shorter R p hσ) (fun _ => rfl)

lemma narrow_cost {Y : Type} [NormedAddCommGroup Y] {b : Bool} {g : ι × ℝ → Y}
    (h : Cost (during R p) b g) : Cost (narrow R) b g :=
  RankOne.pull h (shrink R p) (fun _ => rfl)

lemma opens {Q : ι × ℝ → Prop} (h : ∀ᶠ z in (narrow R).l, Q z) :
    ∀ᶠ P : ℝ in atTop, ∀ᶠ z in (during R P).l, Q z :=
  (narrow_iff.mp h).mono fun _ hi =>
    over_iff.mpr ((boxes_iff.mp hi).mono fun _ hj _ ht => hj _ (abs_le.mpr ht))
end Corner.Separation
