module
public import Resonant.SlowDemod.Coverage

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

lemma pull (hu : Angular R d U) (hf : Tendsto F₁ T.l R.l)
    (he : ∀ j, R.h (F₁ j) = T.h j) : Angular T d (fun j => U (F₁ j)) := by
  intro n
  obtain ⟨C,hC,hb⟩ := (hu n).norm
  refine ⟨hf.eventually (hu n).rapid,C,hC,?_⟩
  filter_upwards [hf.eventually hb] with j hj
  rwa [← he]

structure Sample (R : Regime ι) (v : Normal) (M : Cylinder) (L : Levels) (c a : ℝ) where
  i : ι
  n : ℕ
  m : ℕ
  σ : Bool
  e : Wave
  near : NearEnergy v M L c (R.h i) n m
  high : High (R.h i) n
  low : a ≤ R.h i * n
  mode : CMode v M (R.h i) m (L (R.h i) n m σ) e

def regime (R : Regime ι) (v : Normal) (M : Cylinder) (L : Levels) (c a : ℝ) :
    Regime (Sample R v M L c a) :=
  ⟨comap Sample.i R.l,fun j => R.h j.i,R.down.comp tendsto_comap⟩

theorem uniform (H : SlowDemod.Family v M L ψ c C) (ha : 0 < a) (hu : Angular R d U) (k : ℕ) :
    ∀ᶠ i in R.l, ∀ n m σ e, NearEnergy v M L c (R.h i) n m → High (R.h i) n →
      a ≤ R.h i * n → CMode v M (R.h i) m (L (R.h i) n m σ) e →
      ‖bracket e (U i)‖ ≤ R.h i^k := by
  let T := regime R v M L c a
  have ht : Tendsto Sample.i T.l R.l := tendsto_comap
  have hw : Window T v M L c Sample.n Sample.m :=
    Eventually.of_forall fun i => ⟨i.near,i.high⟩
  have hf := SlowDemod.overlap H hw ha (Eventually.of_forall Sample.low)
    (V := Sample.e) (σ₀ := Sample.σ) (Eventually.of_forall Sample.mode)
    (pull hu ht fun _ => rfl)
  have hh := show ∀ᶠ i in T.l, ‖bracket i.e (U i.i)‖ ≤ T.h i^(k:ℝ) from hf k
  filter_upwards [eventually_comap.mp hh] with i hi n m σ e hn hk hl he
  have hy := hi ⟨i,n,m,σ,e,hn,hk,hl,he⟩ rfl
  simpa only [T,regime,Real.rpow_natCast] using hy

end Corner.SlowWindow
