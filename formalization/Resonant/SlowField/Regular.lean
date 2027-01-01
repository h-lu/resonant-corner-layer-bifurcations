module
public import Resonant.SlowField.Components

@[expose] public noncomputable section
namespace Corner.SlowField
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip Away Mixed
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open ShapeStrip (Block)
open ShapeODE (Growing Profile Sector)
open ShapePeel (sample)
open SlowEnergy (root_pos root_zero root_power delta Thin)
open SlowEnergy renaming root → tenth
open FlatForm (wt)
open WaveBounds (orders eventually_orders)
variable {v : Normal} {P : Revolution} {B : Block v P} {S : Scale} {M : Cylinder}
  {I : Set ℝ} {i j : Axis} {n m k l : ℕ} {F : Profile} {d : ℤ}
  {A : ℕ → Profile} {Z : ShapePencil.Entries} {ρ z h x C ε t : ℝ}
  {ι : Type} {R : Regime ι} {p : ι → Plane} {a w : ι → ℝ}

theorem regular (hr : ρ ∈ interior B.K) (hs : S.L.potential = v.lower) :
    SlowEnergy.Regular S (B.Y ρ) := by
  intro n
  have ht := eventually_all.mpr fun k : Fin (n+1) => eventually_all.mpr fun i =>
    eventually_all.mpr fun j => component hr hs i j k.val
  filter_upwards [ht] with h hh k hk
  exact hh ⟨k,Nat.lt_succ_of_le hk⟩

theorem derivatives (hr : ρ ∈ interior B.K) (hg : Rungs.Ground v S t) (n : ℕ) :
    ∃ C > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ m u, u ∈ SlowSpan.sector v (B.Y ρ) h m →
      SlowEnergy.size S (B.Y ρ) h (SlowEnergy.angle n u) ≤
        C * SlowEnergy.speed h ^ n * waveNorm u :=
  SlowEnergy.bounds B.cal hg (B.torus (interior_subset hr)).1 (regular hr hg.potential) n

end Corner.SlowField
