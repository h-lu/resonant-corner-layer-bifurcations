module
public import Resonant.WaveGram.Test

@[expose] public noncomputable section
namespace Corner.WaveGram
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open Harmonics Ripple Pencil TransportFlow
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {S : Scale} {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {Z : Peel.Entries} {A : RaySeries.Terms} {e : RaySeries.Shifts} {P : RaySeries.Powers}
  {B D : ℝ → Wave} {Q : Action} {i j n m l : ℕ} {h k C b t a z x : ℝ}
  {f g u w : Wave} {q : Window v M} {X Y : Window v M → Wave}
  {d r : Window v M → ℂ} {I J : Axis} {α β : ℂ}
open Truncated FluxSeries
variable {F G : ℕ → Wave} {U V : ℕ → ℕ → Window v M → ℂ}
variable {c : ℝ} {d₁ : Data 2} {D₁ : Set (Corner.E 2)}


structure Approximation (v : Normal) (M : Cylinder) (S : Scale)
    (L : Levels) (ψ : Traveling) (c C : ℝ) (A : RaySeries.Terms) : Prop where
  ready : Compass.Ready v M S L ψ c C
  beta : Envelope.Smooth (betaZero v M)
  ground : A 0 = fun _ => Ripple.ground v
  amplitude : ∀ i, Amplitude (A i)
  splitting : Compass.Splitting v M L c
  estimate : ∀ j : ℕ, 0 < j → ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ n,
    NearEnergy v M L c h n 0 → waveNorm (polynomial v M A j h n - ψ h n 0) ≤ 127*h^j

theorem plane (hv : Calibrated v) (hd : Geometry d₁) (hD : Label d₁ D₁)
    (hm : PlaneModel v d₁ D₁ M) (hl : Enumerates v M L) :
    ∃ S ψ c C A, Approximation v M S L ψ c C A := by
  obtain ⟨S,ψ,c,C,hr⟩ := Compass.ready hv hd hD hm hl
  obtain ⟨Z,A,e,H⟩ := Pencil.plane hv hd hD hm hr.scale
  have ht := sequence H hr
  exact ⟨S,ψ,c,C,A,hr,H.beta,H.series.ground,H.series.amp,
    ht.splitting hv hm.1 hm.2.1 hr,fun j hj =>
      (ht.both hv hm.1 hr j hj).mono fun _ h n hn => (h n hn).2⟩

theorem Approximation.complete (H : Approximation v M S L ψ c C A)
    (ht : M.toroidal = false) (hl : Enumerates v M L)
    (he : WaveExpansion v M L ψ (Compass.angles v M) c) : Waves v M L ψ :=
  H.ready.complete ht hl H.splitting he


end Corner.WaveGram
