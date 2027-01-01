module
public import Resonant.SlowSign.Twice

@[expose] public noncomputable section
namespace Corner.SlowSign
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

def ZeroBound (v : Normal) (M : Cylinder) : Prop :=
  ∀ {ι : Type} {R : Regime ι} {U W : ι → Wave},
    Angular R (-3) U → (∀ᶠ i in R.l, Gap v M (R.h i) 0) →
      (∀ᶠ i in R.l, CInverse v M (R.h i) 0 (U i) (W i)) → Controlled R (-3) W

structure Sample (v : Normal) (M : Cylinder) where
  h : ℝ
  m : ℕ
  u : Wave
  allowed : Allowed v M h m
  center : |SlowSpan.center v h m| ≤ h/2
  sector : u ∈ SlowSpan.sector v M h m
  mass : 2*(bracket u u).re = 1
  w : Bool → Wave
  b : Bool → ℝ
  inverse : ∀ σ, CInverse v M h (degree σ m) (rhs σ M h u) (w σ)
  pair : ∀ σ, bracket (rhs σ M h u) (w σ) = (b σ:ℂ)

def regime (v : Normal) (M : Cylinder) : Regime (Sample v M) :=
  ⟨comap Sample.h (𝓝[>] 0),Sample.h,tendsto_comap⟩

lemma center : ∀ᶠ i in (regime v M).l, |SlowSpan.center v i.h i.m| ≤ i.h/2 :=
  Eventually.of_forall Sample.center

lemma mass : ∀ᶠ i in (regime v M).l, 2*(bracket i.u i.u).re = 1 :=
  Eventually.of_forall Sample.mass

lemma input : Input (regime v M) v M Sample.m Sample.u :=
  SlowMass.input (Eventually.of_forall Sample.sector) mass

lemma inverse (H : Estimates v S M) (ht : M.toroidal = true) (hw : Waves v M L ψ)
    (hz : ZeroBound v M) (σ : Bool) :
    Controlled (regime v M) (-3) (fun i => i.w σ) := by
  cases σ
  · exact hz (SlowSource.sources H input false) (Eventually.of_forall fun i => i.allowed.zero)
      (Eventually.of_forall fun i => i.inverse false)
  exact twice H.cal H.smooth ht hw center (SlowSource.sources H input true).base
    (Eventually.of_forall fun i => i.inverse true)

lemma asymptotic (H : Estimates v S M) (ht : M.toroidal = true) (hw : Waves v M L ψ)
    (hz : ZeroBound v M) (hp : ResolventMoment v (SlowTrial.shift σ) p₀) :
    Tendsto (fun i : Sample v M => |i.b σ - p₀ * SlowMass.density M (amplitude S i.u)|)
      (regime v M).l (𝓝 0) :=
  SlowTrial.limit H input center hp (inverse H ht hw hz σ)
    (Eventually.of_forall fun i => i.inverse σ) (Eventually.of_forall fun i => i.pair σ)

end Corner.SlowSign
