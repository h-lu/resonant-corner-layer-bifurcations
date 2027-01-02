module
public import Resonant.Common.Bounds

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

lemma within {P : ι → ℝ → Prop} (hp : ∀ᶠ i in (narrow R).l, P i.1 (current R i)) :
    ∀ᶠ i in (narrow R).l, ∀ᶠ h in 𝓝 (current R i), P i.1 h := by
  obtain ⟨q,hq⟩ := (narrow_iff.mp hp).exists
  apply narrow_iff.mpr
  filter_upwards [eventually_gt_atTop q] with p h
  apply boxes_iff.mpr
  filter_upwards [R.pos,R.zero.eventually (gt_mem_nhds zero_lt_one),boxes_iff.mp hq]
    with i hi hl hh t ht
  filter_upwards [near_h hi (Real.rpow_lt_rpow_of_exponent_gt hi hl h) ht] with y hy
  obtain ⟨u,hu,rfl⟩ := hy
  exact hh u hu

abbrev timed {Y : Type} (Z : ι → Stage B) (R : Regime ι) (f : Stage B → ℝ → Y) :=
  fun i : ι × ℝ => track Z R f i.1

namespace Estimates
variable (h₀ : Estimates R Z L A)
include h₀

lemma near : ∀ᶠ i in (narrow R).l,
    ∀ᶠ h in 𝓝 (current R i), (Z i.1).frame h (R.h i.1^L) (R.h i.1^A) :=
  within (P := fun i h => (Z i).frame h (R.h i^L) (R.h i^A)) h₀.frames

lemma ranges : ∀ᶠ i in (narrow R).l, ∃ ε, Interval (Z i.1).base (Z i.1).ref ε ∧
    current R i ∈ Ioo 0 ε :=
  h₀.interval (R' := narrow R) (π := Prod.fst) (shrink_fst R) (fun _ => rfl) (narrow_var R)

lemma stable : ∀ᶠ i in (narrow R).l, Mixed.Stable (centerOp (now Z R Stage.pot i)
    (now Z R Stage.freq i) (now Z R Stage.vec i)) := by
  have he := ScalarModel.small_smul (E := Operator B)
    (h₀.freq_flat (R' := narrow R) (π := Prod.fst) (shrink_fst R) (fun _ => rfl) (narrow_var R))
    h₀.line.green_cost
  have hg := (tendsto_const_nhds (x := ContinuousLinearMap.id ℝ (X B))).sub (flat_zero he)
  rw [sub_zero] at hg
  exact hg.eventually (stable_id B)

lemma moving : Moving (narrow R) Prod.snd (timed Z R Stage.pot) (timed Z R Stage.freq)
    (timed Z R Stage.vec) (fun i => radius (current R i) (R.h i.1^L)) := by
  have hs : ∀ᶠ i in (narrow R).l,
      ContDiffAt ℝ ∞ (timed Z R Stage.freq i) i.2 ∧
      ContDiffAt ℝ ∞ (timed Z R Stage.vec i) i.2 := by
    filter_upwards [h₀.near,h₀.ranges] with i hi ht
    obtain ⟨ε,hg,h⟩ := ht
    have hv := vector_smooth hg h (hi.mono fun _ h' => h'.margin) hi.self_of_nhds.oriented
    have hx := (time_smooth (R.h i.1)).contDiffAt (x := i.2)
    refine ⟨?_,hv.2.comp (f := timeH (R.h i.1)) i.2 hx⟩
    exact (hv.1.div (contDiffAt_id.pow 2)
      (pow_ne_zero _ hi.self_of_nhds.margin.reg.pos.ne')).comp (f := timeH (R.h i.1)) i.2 hx
  refine ⟨h₀.line,?_,hs.mono fun _ hi => hi.1,hs.mono fun _ hi => hi.2,h₀.stable⟩
  filter_upwards [h₀.near] with i hi
  filter_upwards [(time_smooth (R.h i.1)).continuous.continuousAt.eventually hi] with t ht
  exact ⟨_,(Z i.1).isolated ht.margin ht.unit⟩

end Estimates

end Corner.Common
