module
public import Resonant.Mixed.Moving

@[expose] public noncomputable section
namespace Corner.PulseTrack
open Mixed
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



open Physical Nonlinear Folds Reduce Crossing Isolate RankOne
variable {N : ℕ} {B : Base N} {p e : ι → Y → X B} {a : ι → Y → ℝ} {κ : ι → ℝ}


lemma direction {p e : Y → X B} {a : Y → ℝ} {t : Y} {r : ℝ}
    (hs : IsolatedLine (p t) (a t) (e t) r)
    (he : ∀ᶠ z in 𝓝 t, Fixed (p z) (a z) (e z) ∧ pair B (e z) (e z) = 1)
    (hp : DifferentiableAt ℝ p t) (ha : DifferentiableAt ℝ a t)
    (hv : DifferentiableAt ℝ e t) (v : Y) :
    fderiv ℝ a t v = pair B (e t) (fderiv ℝ p t v * e t) ∧
    centerOp (p t) (a t) (e t) (fderiv ℝ e t v) =
      green (p t) (a t) (e t) (-(fderiv ℝ p t v * e t)) := by
  let c := fun s : ℝ => t + s • v
  have hc : HasDerivAt c v 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add t)
  have h0 : c 0 = t := by simp [c]
  have hg {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {g : Y → A}
      (h : DifferentiableAt ℝ g t) : HasDerivAt (g ∘ c) (fderiv ℝ g t v) 0 := by
    have hd : HasFDerivAt g (fderiv ℝ g t) (c 0) := h0.symm ▸ h.hasFDerivAt
    exact hd.comp_hasDerivAt 0 hc
  have hx : Tendsto c (𝓝 0) (𝓝 t) := h0 ▸ hc.continuousAt
  have hm := motion (p := p ∘ c) (a := a ∘ c) (e := e ∘ c) (r := r) (t := 0)
    (by simpa only [Function.comp_apply,h0] using hs)
    (hx.eventually he) (hg hp).differentiableAt (hg ha).differentiableAt (hg hv).differentiableAt
  rw [(hg hp).deriv,(hg ha).deriv,(hg hv).deriv] at hm
  simp only [Function.comp_apply,h0] at hm
  exact hm

structure Varying (R : Regime ι) (τ : ι → Y) (p : ι → Y → X B) (a : ι → Y → ℝ)
    (e : ι → Y → X B) (κ : ι → ℝ) : Prop where
  line : FamilyLine R (fun i => p i (τ i)) (fun i => a i (τ i)) (fun i => e i (τ i)) κ
  near : ∀ᶠ i in R.l, ∀ᶠ t in 𝓝 (τ i), ∃ r, IsolatedLine (p i t) (a i t) (e i t) r
  eigen : ∀ᶠ i in R.l, ContDiffAt ℝ ∞ (a i) (τ i)
  mode : ∀ᶠ i in R.l, ContDiffAt ℝ ∞ (e i) (τ i)
  stable : ∀ᶠ i in R.l, Mixed.Stable (centerOp (p i (τ i)) (a i (τ i)) (e i (τ i)))

namespace Varying
variable (h : Varying R τ p a e κ)
include h

lemma equations (hp : Path R τ false n p) (v : ι → Y) :
    ∀ᶠ i in R.l, ∀ᶠ t in 𝓝 (τ i),
      step a v i t = pair B (e i t) (step p v i t * e i t) ∧
      centerOp (p i t) (a i t) (e i t) (step e v i t) =
        green (p i t) (a i t) (e i t) (-(step p v i t * e i t)) := by
  filter_upwards [hp.reg,h.near,h.eigen,h.mode] with i hi he ha hv
  filter_upwards [nearby hi,nearby ha,nearby hv,eventually_eventually_nhds.mpr he]
    with t ht ht' ht'' hq
  exact direction hq.self_of_nhds.choose_spec
    (hq.mono fun _ hh => ⟨hh.choose_spec.mode.fixed,hh.choose_spec.mode.unit⟩) ht ht' ht'' (v i)

end Varying



namespace Varying
variable (h : Varying R τ p a e κ)
include h

theorem jets (hp : Path R τ false n p) :
    Path R τ false n a ∧ Path R τ false n e := by
  induction n with
  | zero => exact ⟨⟨h.eigen,h.line.level⟩,⟨h.mode,h.line.vec⟩⟩
  | succ n ih =>
    obtain ⟨ha,he⟩ := ih hp.down
    have hg := hp.down.green ha he h.line
    have hc : Path R τ false n (fun i t => centerOp (p i t) (a i t) (e i t)) :=
      (Run.const R τ n (ContinuousLinearMap.id ℝ (X B))).sub (hg.smul ha)
    refine ⟨ha.build fun v hv => ?_,he.build fun v hv => ?_⟩
    · exact (he.pairing ((hp.next hv).mul he)).congr
        ((h.equations hp v).mono fun _ hi => hi.mono fun _ hj => hj.1)
    refine hc.solve (hg.app ((hp.next hv).mul he).neg)
      (h.mode.mono fun _ hi =>
        (hi.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const)
      ((h.equations hp v).mono fun _ hi => hi.mono fun _ hj => hj.2)
      (h.stable.mono fun _ hi => hi.1) ?_
    exact Cost.of_le (Rate.const R (show 0 ≤ ‖(ContinuousLinearMap.id ℝ (X B)).inverse‖ + 1
      by positivity)) (h.stable.mono fun _ hi => hi.2)

lemma spatial (hp : ∀ j, Fields R τ false n j p) (k : ℕ) :
    Fields R τ false n k e := by
  induction k with
  | zero => exact (h.jets (hp 0).base).2.spatial
  | succ k ih =>
    have ha := (h.jets (hp 0).base).1
    have hx := ((field_one B R τ n k).sub (hp k)).timesField ih
    apply (hx.add (ih.smul ha)).gain.congr
    exact h.near.mono fun _ hi => hi.mono fun _ hj => hj.choose_spec.mode.fixed.symm


end Varying


end Corner.PulseTrack
