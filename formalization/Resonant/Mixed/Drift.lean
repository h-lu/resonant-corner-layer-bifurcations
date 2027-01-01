module
public import Resonant.Mixed.Windows
public import Resonant.Mixed.Second
public import Resonant.RankOne.Accurate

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

open Corner.Germ

lemma recenter (hh : Down H) {σ : ℕ × ℝ → ℝ} (hs : Cost (regime hh) true σ) :
    Tendsto (fun i : ℕ × ℝ => (i.1,σ i)) (regime hh).l (regime hh).l := by
  intro s he
  obtain ⟨p,hp⟩ := (short_iff.mp (show ∀ᶠ i in short H, i ∈ s from he)).exists
  change ∀ᶠ i in (regime hh).l, (i.1,σ i) ∈ s
  filter_upwards [(short_fst H).eventually hp,hs p] with i hi hσ
  exact hi _ hσ

lemma drift (hh : Down H) {a : ℕ → Line}
    (ha : Path (regime hh) Prod.snd false 2 (fun i => a i.1)) :
    Cost (regime hh) true (fun i => deriv (a i.1) i.2 - deriv (a i.1) 0) := by
  apply flat_drift (f := fun i => deriv (a i.1)) (short_time hh)
  · intro σ hs
    exact (recenter hh hs).eventually ha.deriv.reg
  intro σ hs
  exact pull ha.deriv.deriv.val (recenter hh hs) (fun _ => rfl)

lemma speed_change (hh : Down H) {a : ℕ → Line}
    (ha : Path (regime hh) Prod.snd false 2 (fun i => a i.1)) :
    Cost (regime hh) true (fun i => (deriv (a i.1) 0)^2 - (deriv (a i.1) i.2)^2) := by
  have hx := drift hh ha
  have ht := ha.deriv.val
  have hc := ht.sub hx.bounded
  apply ((neg_cost hx).mul (hc.add ht)).congr
  exact Eventually.of_forall fun i => by ring

omit [NormedSpace ℝ Y] in
lemma tends_input {R : Regime ι} {w : ℝ × ι → Y} (hw : Cost (powers R) true w) :
    ∀ᶠ K in atTop, Tendsto (fun i => w (K,i)) R.l (𝓝 0) := by
  filter_upwards [powers_iff.mp (hw 1)] with K hk
  exact squeeze_zero_norm' hk (R.rpow one_pos)

omit [NormedSpace ℝ Y] in
lemma tends_window {w : ℕ × ℝ → Y} (hh : Down H)
    (hw : ∀ᶠ i in short H, ‖w i‖ ≤ H i.1 ^ (1:ℝ)) :
    ∀ᶠ p in atTop, Tendsto w (window hh p).l (𝓝 0) := by
  filter_upwards [short_iff.mp hw] with p hp
  apply squeeze_zero_norm' _ ((window hh p).rpow one_pos)
  exact hp

lemma small_windows (hp : Prepared B U H J L A₀ c) :
    ∀ᶠ K in atTop, ∀ᶠ p in atTop, Tendsto (curve B U H J K) (window hp.down p).l (𝓝 0) := by
  filter_upwards [powers_iff.mp (hp.fading 1)] with K hk
  exact tends_window hp.down hk
end Corner.Mixed
