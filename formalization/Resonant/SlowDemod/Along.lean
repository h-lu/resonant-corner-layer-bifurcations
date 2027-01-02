module
public import Resonant.SlowDemod.Family

@[expose] public noncomputable section
namespace Corner.SlowDemod
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Quartic
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {f g w u e : Wave} {a b x y h c r t C A B ε δ ρ η γ z : ℝ} {n m j i k l : ℕ}
  {S : Scale} {σ τ : Bool} {α β : ℂ}
open Strip
open Rungs (Ground weight_nn)
open Words (cell comm slope)
variable {I J : Axis} {F G : Strip.Field} {q s D : ℝ} {p : Plane}
open SlowEnergy (angle size speed root_pos size_nn wave_le vertical)
open SlowEnergy renaming root → tenth
open Orbit
variable {φ : Orbit.Plane → ℂ}
open Away (Regime)
variable {ι : Type} {R : Regime ι} {X Y Z : ι → ℝ} {d e₁ e₂ : ℤ} {U V W : ι → Wave} {N : ι → ℕ}
open SlowSup GroundSlice SmallBand
open GroundBand (margin margin_pos)
open SlowEnergy (Thin price price_nn)
open SlowProject
open Carrier (Radial Circular forcingLine)
variable {F₀ G₀ : Line} {a₀ a₁ : ℝ → ℂ} {D₀ D₁ : ι → ℝ → ℂ} {P Q : ι → Wave}
open SlowSource
open Carrier (Response)
variable {m₀ : ι → ℕ} {p₀ : ℝ} {B₀ : ι → ℝ}
open SlowTrial (degree offset)
open Centers (drift drift_pos energy_eq)
open CubicDecay (Bounded Slow tone osc)
variable {P₀ : PhaseFamily} {A₀ : ι → ℂ}

def Window (R : Regime ι) (v : Normal) (M : Cylinder) (L : Levels) (c : ℝ)
    (N m : ι → ℕ) :=
  ∀ᶠ i in R.l, NearEnergy v M L c (R.h i) (N i) (m i) ∧ High (R.h i) (N i)

def wave (R : Regime ι) (ψ : Traveling) (N m : ι → ℕ) := fun i => ψ (R.h i) (N i) (m i)
def envelope (R : Regime ι) (ψ : Traveling) (N m : ι → ℕ) :=
  fun i => demodulate (N i) (wave R ψ N m i)

lemma frames (H : Family v M L ψ c C) (hw : Window R v M L c N m₀) :
    ∀ᶠ i in R.l, PairFrame v M L (R.h i) (N i) (m₀ i) (wave R ψ N m₀ i) :=
  ((R.down.eventually H.frame).and hw).mono fun _ hi => hi.1 _ _ hi.2.1 hi.2.2

lemma deviation (H : Family v M L ψ c C) (hw : Window R v M L c N m₀) :
    UniformDecay R (fun i => envelope R ψ N m₀ i - Ripple.ground v) := by
  have hr := (frames H hw).mono fun i hi => sub_rapid (WaveBounds.demod_rapid hi.1 (N i))
    (Ripple.ground_ok H.cal)
  refine ⟨hr,fun k => ?_⟩
  obtain ⟨b,hb,he⟩ := H.first k
  have hp := H.smooth.1
  refine ⟨b*(1/M.ρ),by positivity,?_⟩
  filter_upwards [R.down.eventually he,hw,R.pos] with i hi hj hk z x
  exact (hi _ _ hj.1 hj.2 z x).trans (mul_le_mul_of_nonneg_left (ratio H.smooth hk hj.2) hb.le)

lemma slow (H : Family v M L ψ c C) (hw : Window R v M L c N m₀) :
    Slow R (envelope R ψ N m₀) := by
  have he := (deviation H hw).slow
  have hg := (constant R (Ripple.ground_ok H.cal)).slow
  intro n
  refine ((he n).add (hg n)).congr ?_
  filter_upwards [he.rapid] with i hi
  rw [← CubicDecay.iterate_add hi (Ripple.ground_ok H.cal),sub_add_cancel]

lemma bounded (hf : Bounded R U) : Controlled R 0 U := by
  obtain ⟨A,hA,ha⟩ := hf
  exact ⟨ha.mono fun _ hi => hi.1,(SlowSup.Bound.const R hA.le).mono
    (fun _ => wave_nonneg _) (ha.mono fun _ hi => hi.2.1)⟩

lemma toAngular (hf : Slow R U) : Angular R 0 U :=
  fun n => (bounded (hf n)).lower (by omega)

end Corner.SlowDemod
