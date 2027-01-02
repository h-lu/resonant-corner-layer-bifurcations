module
public import Resonant.Mixed.Time
public import Resonant.RankOne.Bounds

@[expose] public noncomputable section
namespace Corner.Mixed
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
open scoped ContDiff
open Away
variable {ι Y Z W V : Type}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {R : Regime ι} {τ : ι → Y} {n m k : ℕ} {b : Bool}
    {f g : ι → Y → Z} {P : (ι → Z) → Prop} {Q : (ι → W) → Prop}


open RankOne
variable {T : ι → Y → Z →L[ℝ] Z} {A : ι → Y → Z →L[ℝ] W}

lemma Run.testOp (hs : ∀ᶠ i in R.l, ContDiffAt ℝ ∞ (A i) (τ i))
    (ha : ∀ u, Cost R false u → Path R τ b n (fun i x => A i x (u i))) :
    Path R τ b n A := by
  induction n generalizing A with
  | zero => exact ⟨hs,operator_cost fun u hu => (ha u hu).val⟩
  | succ n ih =>
    apply (ih hs fun u hu => (ha u hu).down).build
    intro v hv
    apply ih (hs.mono fun _ hi =>
      (hi.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const)
    intro u hu
    apply ((ha u hu).next hv).congr
    filter_upwards [hs] with i hi
    filter_upwards [nearby hi] with y hy
    have hd := (ContinuousLinearMap.apply ℝ W (u i)).hasFDerivAt.comp y hy.hasFDerivAt
    exact (DFunLike.congr_fun hd.fderiv (v i)).symm

lemma Run.solve (ha : Path R τ false n T) (hg : Path R τ b n g)
    (hs : ∀ᶠ i in R.l, ContDiffAt ℝ ∞ (f i) (τ i))
    (he : ∀ᶠ i in R.l, ∀ᶠ y in 𝓝 (τ i), T i y (f i y) = g i y)
    (hi : ∀ᶠ i in R.l, (T i (τ i)).IsInvertible)
    (hc : Cost R false (fun i => (T i (τ i)).inverse)) : Path R τ b n f := by
  induction n generalizing f g with
  | zero =>
    refine ⟨hs,(Isolate.apply_right hc hg.val).congr ?_⟩
    filter_upwards [hi,he] with i hi he
    exact (hi.inverse_apply_eq.mpr he.self_of_nhds.symm).symm
  | succ n ih =>
    have h := ih ha.down hg.down hs he
    apply h.build
    intro v hv
    refine ih ha.down ((hg.next hv).sub ((ha.next hv).app h))
      (hs.mono fun _ hi => (hi.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const) ?_
    filter_upwards [ha.reg,hs,he] with i ha hf he
    filter_upwards [nearby ha,nearby hf,eventually_eventually_nhds.mpr he] with y ht hu hy
    have hf' := (ht.hasFDerivAt.clm_apply hu.hasFDerivAt).congr_of_eventuallyEq
      (show g i =ᶠ[𝓝 y] (fun x => T i x (f i x)) from EventuallyEq.symm hy)
    exact eq_sub_of_add_eq (DFunLike.congr_fun hf'.fderiv (v i)).symm

lemma Run.inverse [CompleteSpace Z] (ha : Path R τ false n T)
    (hi : ∀ᶠ i in R.l, (T i (τ i)).IsInvertible)
    (hc : Cost R false (fun i => (T i (τ i)).inverse)) :
    Path R τ false n (fun i x => (T i x).inverse) := by
  have hs : ∀ᶠ i in R.l, ContDiffAt ℝ ∞ (fun x => (T i x).inverse) (τ i) :=
    (ha.reg.and hi).mono fun _ hh =>
      ContDiffAt.comp (g := fun L : Z →L[ℝ] Z => L.inverse) _
        hh.2.contDiffAt_map_inverse hh.1
  apply testOp hs
  intro u hu
  refine solve ha (fixed hu) (hs.mono fun _ hh => hh.clm_apply contDiffAt_const) ?_ hi hc
  filter_upwards [ha.reg,hi] with i h hi
  filter_upwards [h.continuousAt.eventually hi.eventually_nhds] with y hy
  exact (hy.inverse_apply_eq.mp rfl).symm
end Corner.Mixed
