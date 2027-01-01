module
public import Resonant.Mixed.Frame
public import Resonant.Scalar.Fading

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
variable {H : ℕ → ℝ} {J : ℕ → ℕ} {p c K T : ℝ}

abbrev window (hh : Down H) (p : ℝ) := boxes (centers hh) p
def label (J : ℕ → ℕ) (w : ℕ × ℝ) := J w.1

def Sufficient (B : Base N) (U : Family N) (H : ℕ → ℝ) (J : ℕ → ℕ)
    (L A₀ : ℝ) (w : ℕ × ℝ) :=
  (∀ᶠ h in 𝓝 (moveTime H w), Frame B U h (J w.1) (H w.1 ^ L) (H w.1 ^ A₀)) ∧
    Stable (adjusted B U (J w.1) (moveTime H w))

variable (hp : Prepared B U H J L A₀ c)
include hp

lemma stable : ∀ᶠ i in (regime hp.down).l,
    Stable (adjusted B U (J i.1) (moveTime H i)) := by
  have he : Cost (regime hp.down) true
      (fun i => level B U (J i.1) (moveTime H i) • op B U (J i.1) (moveTime H i)) :=
    ScalarModel.small_smul (E := Operator B) hp.level_cost hp.operator_cost
  have hg := (tendsto_const_nhds (x := ContinuousLinearMap.id ℝ (X B))).sub (flat_zero he)
  rw [sub_zero] at hg
  filter_upwards [hg.eventually (stable_id B)] with i hi
  simpa only [adjusted,centerOp,Crossing.reduced,RankOne.op,RankOne.right,
    smul_smul,div_eq_mul_inv] using hi

lemma sufficient : ∀ᶠ i in short H, Sufficient B U H J L A₀ i := by
  obtain ⟨p₀,he⟩ := (short_iff.mp hp.scope.frames).exists
  apply short_iff.mpr
  filter_upwards [eventually_gt_atTop p₀,short_iff.mp (stable hp)] with p hq hi
  filter_upwards [he,shorter hp.down hq,hi] with i hh hs ha t ht
  refine ⟨?_,ha t ht⟩
  filter_upwards [near_h (hp.down.1 i) hs ht] with y hy
  obtain ⟨s,hw,rfl⟩ := hy
  exact hh s hw

lemma windows (hv : Calibrated v) (hl : Label B.d D) (hu : Reference v B.d D U) :
    ∀ᶠ p in atTop, FrameBounds B U (window hp.down p) Prod.snd (label J) L A₀ := by
  filter_upwards [short_iff.mp (sufficient hp),eventually_gt_atTop (0:ℝ)] with p hi hh
  have hw : ∀ᶠ i in (window hp.down p).l, Sufficient B U H J L A₀ i := hi
  have ht := boxes_small (centers hp.down) hh
  exact ⟨⟨ht,hp.reg,hp.weights,hp.flat,hw.mono fun _ hi => hi.1.self_of_nhds⟩,
    hw.mono fun _ hi => hi.1,hw.mono fun _ hi => hi.2,potential_jets hv hl hu ht⟩

lemma shrinking (hv : Calibrated v) (hl : Label B.d D) (hu : Reference v B.d D U) :
    FrameBounds B U (regime hp.down) Prod.snd (label J) L A₀ :=
  ⟨hp.scope,(sufficient hp).mono fun _ hi => hi.1,stable hp,
    potential_jets hv hl hu hp.scope.time⟩
end Corner.Mixed
