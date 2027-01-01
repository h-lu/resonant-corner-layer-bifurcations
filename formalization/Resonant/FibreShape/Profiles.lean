module
public import Resonant.ShapeDefect.Profiles

@[expose] public noncomputable section
namespace Corner
open Set Filter Topology MeasureTheory
open scoped ContDiff Classical RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
namespace ShapeDefect

/-- Data needed by the sum and spectral estimates. A separate equation
identifies the profiles for each rotational dimension. -/
structure AxialProfiles (v : Normal) (P : Revolution) (S : ℕ → ShapeODE.Profile) : Prop where
  data : ∀ i : ℕ, ShapeODE.Growing P.I (1+(i:ℤ)) (S i)
  zero : S 0 = ShapeODE.lead v P
  odd : ∀ ρ ∈ P.I, ∀ x, Function.Odd (S 1 (ρ,x))

lemma AxialProfiles.lead_term {v : Normal} {P : Revolution} {S : ℕ → ShapeODE.Profile}
    (hs : AxialProfiles v P S) (ρ x s : ℝ) :
    shaped S 0 ρ s x = v.lower (s / (ShapeAngle.base P ρ).a x) / ((ShapeAngle.base P ρ).a x)^2 := by
  rw [shaped,hs.zero]
  exact ShapeODE.leading_value v P ρ s x

end ShapeDefect

end Corner
