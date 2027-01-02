module
public import Resonant.Mixed.Line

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

open Physical Nonlinear Folds Reduce Crossing Away Isolate RankOne
variable {N : ℕ} {B : Base N} {U : Family N} {D : Set (E N)} {v : Normal}
    {u w : ι → Y → X B} {σ : ι → ℝ} {I : ι → ℕ} {L A₀ ε : ℝ}
variable {p e : ι → ℝ → X B} {a : ι → Line} {κ : ι → ℝ}

def centerOp (p : X B) (a : ℝ) (e : X B) : Operator B :=
  ContinuousLinearMap.id ℝ _ - a • green p a e

def Stable (T : Operator B) : Prop :=
  T.IsInvertible ∧ ‖T.inverse‖ ≤ ‖(ContinuousLinearMap.id ℝ (X B)).inverse‖ + 1

lemma stable_id (B : Base N) : ∀ᶠ T in 𝓝 (ContinuousLinearMap.id ℝ (X B)), Stable T := by
  have h : (ContinuousLinearMap.id ℝ (X B)).IsInvertible :=
    ⟨ContinuousLinearEquiv.refl ℝ _,rfl⟩
  exact h.eventually_nhds.and
    ((h.contDiffAt_map_inverse (n := ∞)).continuousAt.norm.eventually
      (Iic_mem_nhds (lt_add_one _)))

structure Moving (R : Regime ι) (σ : ι → ℝ) (p : ι → ℝ → X B) (a : ι → Line)
    (e : ι → ℝ → X B) (κ : ι → ℝ) : Prop where
  line : FamilyLine R (fun i => p i (σ i)) (fun i => a i (σ i)) (fun i => e i (σ i)) κ
  near : ∀ᶠ i in R.l, ∀ᶠ t in 𝓝 (σ i), ∃ r, IsolatedLine (p i t) (a i t) (e i t) r
  eigen : ∀ᶠ i in R.l, ContDiffAt ℝ ∞ (a i) (σ i)
  mode : ∀ᶠ i in R.l, ContDiffAt ℝ ∞ (e i) (σ i)
  stable : ∀ᶠ i in R.l, Stable (centerOp (p i (σ i)) (a i (σ i)) (e i (σ i)))

namespace Moving
variable (h : Moving R σ p a e κ)
include h

lemma equations (hp : Path R σ false n p) :
    ∀ᶠ i in R.l, ∀ᶠ t in 𝓝 (σ i),
      deriv (a i) t = pair B (e i t) (deriv (p i) t * e i t) ∧
      centerOp (p i t) (a i t) (e i t) (deriv (e i) t) =
        green (p i t) (a i t) (e i t) (-(deriv (p i) t * e i t)) := by
  filter_upwards [hp.reg,h.near,h.eigen,h.mode] with i hi he ha hv
  filter_upwards [nearby hi,nearby ha,nearby hv,eventually_eventually_nhds.mpr he]
    with t ht ht' ht'' hq
  exact motion hq.self_of_nhds.choose_spec
    (hq.mono fun _ hh => ⟨hh.choose_spec.mode.fixed,hh.choose_spec.mode.unit⟩) ht ht' ht''

theorem jets (hp : Path R σ false n p) :
    Path R σ false n a ∧ Path R σ false n e := by
  induction n with
  | zero => exact ⟨⟨h.eigen,h.line.level⟩,⟨h.mode,h.line.vec⟩⟩
  | succ n ih =>
    obtain ⟨ha,he⟩ := ih hp.down
    have dq := hp.deriv.mul he
    have hg := hp.down.green ha he h.line
    have hc : Path R σ false n (fun i t => centerOp (p i t) (a i t) (e i t)) :=
      (Run.const R σ n (ContinuousLinearMap.id ℝ (X B))).sub (hg.smul ha)
    have ht := h.equations hp
    refine ⟨ha.via_deriv ((he.pairing dq).congr
      (ht.mono fun _ hi => hi.mono fun _ hj => hj.1)),he.via_deriv ?_⟩
    refine hc.solve (hg.app dq.neg) (h.mode.mono fun _ hi => hi.derivWithin (by simp))
      (ht.mono fun _ hi => hi.mono fun _ hj => hj.2) (h.stable.mono fun _ hi => hi.1) ?_
    exact Cost.of_le (Rate.const R (show 0 ≤ ‖(ContinuousLinearMap.id ℝ (X B)).inverse‖ + 1
      by positivity)) (h.stable.mono fun _ hi => hi.2)

lemma spatial (hp : ∀ j, Fields R σ false n j p) (k : ℕ) :
    Fields R σ false n k e := by
  induction k with
  | zero => exact (h.jets (hp 0).base).2.spatial
  | succ k ih =>
    have ha := (h.jets (hp 0).base).1
    have hx := ((field_one B R σ n k).sub (hp k)).timesField ih
    apply (hx.add (ih.smul ha)).gain.congr
    exact h.near.mono fun _ hi => hi.mono fun _ hj => hj.choose_spec.mode.fixed.symm

end Moving
end Corner.Mixed
