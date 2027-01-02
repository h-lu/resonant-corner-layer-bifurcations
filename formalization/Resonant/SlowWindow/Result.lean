module
public import Resonant.SlowWindow.Zero
public import Resonant.ShapeExpansion.Package

@[expose] public noncomputable section
namespace Corner.SlowWindow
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
open SlowDemod (Window)
variable {J₀ : Type} {T : Regime J₀} {F₁ : J₀ → ι}

open ShapeStrip (Block)
variable {P₁ : Revolution} {B₁ : Block v P₁}

theorem estimates (hr : ρ ∈ interior B₁.K) : ∃ S, Estimates v S (B₁.Y ρ) := by
  obtain ⟨S,hs⟩ := Meridian.scale B₁.cal.lower
  exact ⟨S,B₁.cal,(B₁.torus (interior_subset hr)).1,Rungs.ground B₁.cal hs,
    SlowField.regular hr hs⟩

theorem low_meridian (hr : ρ ∈ interior B₁.K) (hs : SeparateDegrees v (B₁.Y ρ)) :
    LowMeridian v (B₁.Y ρ) (B₁.levels ρ) := by
  obtain ⟨S,H⟩ := estimates hr
  exact low H (B₁.torus (interior_subset hr)).2.1 (ShapeExpansion.waves hr) hs

theorem analysis (hv : Calibrated v) (hf : TorusFamily P₁)
    (hg : ∀ (B : Block v P₁) K, ShapeInterval P₁.I K → K ⊆ interior B.K →
      ∀ᵐ ρ ∂volume, ρ ∈ K → SeparateDegrees v (B.Y ρ) →
        Interaction v (B.Y ρ) (B.levels ρ) (ShapeFrame.waves B ρ)) :
    TorusAnalysis v P₁ :=
  ShapeExpansion.analysis hv hf (fun _ _ hr hs => low_meridian hr hs) hg

end Corner.SlowWindow
