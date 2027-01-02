module
public import Resonant.SlowWindow.Index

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

lemma price (b : ℝ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ j : ℕ, h*j ≤ b → ↑j * h^10 ≤ h^8 := by
  have he := Azimuth.small.const_mul b
  rw [mul_zero] at he
  filter_upwards [he.eventually (ge_mem_nhds one_pos),eventually_mem_nhdsWithin]
    with h hh hp j hj
  change 0 < h at hp
  calc
    _ = ((h*j)*h)*h^8 := by ring
    _ ≤ _ := mul_le_of_le_one_left (by positivity)
      ((mul_le_mul_of_nonneg_right hj hp.le).trans hh)

lemma small (H : SlowDemod.Family v M L ψ c C) (hu : Angular R d U) :
    ∀ᶠ i in R.l, SlowParseval.Small v M (R.h i) 0 (width v c) (U i) := by
  have ht := uniform H (lower_pos H.cal H.smooth) hu 10
  filter_upwards [R.down.eventually H.law,R.down.eventually (momentum H),
    R.down.eventually (price (2*upper v M+1)),ht] with i hi hk hp hh j a e ho ha he
  obtain ⟨n,σ,rfl,rfl⟩ := label hi.1 ho
  obtain ⟨hn,hw,hl,hj⟩ := hk _ _ ha
  exact (mul_le_mul_of_nonneg_left (hh _ _ σ _ hn hw hl he)
    (Nat.cast_nonneg _)).trans (hp _ hj)

theorem zero (E : Estimates v S M) (ht : M.toroidal = true) (hw : Waves v M L ψ) :
    SlowSign.ZeroBound v M := by
  obtain ⟨c,C,H⟩ := SlowDemod.family E.cal E.smooth ht hw
  have ha := E.cal.a_pos
  have hd : 0 < width v c := lt_min H.pos (by positivity)
  intro ι R U W hf hz hu
  exact SlowParseval.bound (N := fun _ => 0) E hd (by decide : (-3:ℤ) ≤ 0)
    hz hf.base (small H hf) hu

theorem low (E : Estimates v S M) (ht : M.toroidal = true) (hw : Waves v M L ψ)
    (hs : SeparateDegrees v M) : LowMeridian v M L :=
  SlowSign.low E ht hw hs (zero E ht hw)

end Corner.SlowWindow
