module
public import Resonant.Mixed.Bending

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

open Corner.Germ ScalarModel

lemma combine_curvature {a a₀ y z : ι → ℝ}
    (ha : Cost R false a) (he : Cost R true (fun i => a₀ i ^2 - a i ^2))
    (hz : Cost R true (fun i => z i - -(1/4)))
    (hy : Cost R true (fun i => y i - 2*(a i)^2*z i)) :
    Cost R true (fun i => y i + a₀ i ^2/2) := by
  have h := hz.mul_left ((Cost.const R (2:ℝ)).mul (ha.mul ha))
  apply ((hy.add h).add (he.mul (Cost.const R ((1:ℝ)/2)))).congr
  exact Eventually.of_forall fun i => by ring

variable {g : Param (X B) → ℝ}

lemma bends (hp : Prepared B U H J L A₀ c)
    (h : FrameBounds B U (regime hp.down) Prod.snd (label J) L A₀)
    (hg : Principal g) :
    Cost (powers (regime hp.down)) true (fun i =>
      iteratedDeriv 2 (measured B U H J i.1 g i.2.1) i.2.2 +
        (deriv (value B U (H i.2.1) (J i.2.1)) 0)^2/2) := by
  obtain ⟨hg,q,hq,hq0,he⟩ := hg
  have ha := h.eigen 2
  have hc := speed_change (a := fun j => value B U (H j) (J j)) hp.down ha
  have hz := flat_map hq hp.fading
  rw [hq0] at hz
  refine combine_curvature (base_cost ha.deriv.val) (base_cost hc) hz (power_flat ?_)
  filter_upwards [tends_input hp.fading] with K hk
  exact (depth_flat (K := K) h hp.level_cost hk hg hq he).2

lemma curvature (hp : Prepared B U H J L A₀ c)
    (h : FrameBounds B U (regime hp.down) Prod.snd (label J) L A₀)
    (hg : Principal g) (E : ℝ) :
    ∀ᶠ K : ℝ in atTop, ∀ᶠ p : ℝ in atTop, ∀ᶠ j in atTop, ∀ t : ℝ, |t| ≤ H j^p →
      |iteratedDeriv 2 (measured B U H J K g j) t +
        (deriv (value B U (H j) (J j)) 0)^2/2| ≤ H j^E :=
  powers_iff.mp (bends hp h hg E)

lemma scale_jets (hp : Prepared B U H J L A₀ c)
    (hv : Calibrated v) (hl : Label B.d D) (hu : Reference v B.d D U) :
    ∀ᶠ K : ℝ in atTop, ∀ᶠ p : ℝ in atTop,
      ∀ j : ℕ, ∃ C > (0:ℝ), ∀ᶠ i in atTop, ∀ t : ℝ, |t| ≤ H i^p →
        |iteratedDeriv j (scaleFamily (params B U (J i) (H i) (H i^K))) t| ≤ C*H i^(-C) := by
  filter_upwards [small_windows hp] with K hk
  filter_upwards [windows hp hv hl hu,hk] with p h he j
  have hr := (h.param j K).map scale_reg he
  exact Variation.Growth.finish (hr.level j le_rfl) (window hp.down p).scale
end Corner.Mixed
