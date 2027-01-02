module
public import Corner.Basic

@[expose] public noncomputable section
namespace Corner
open Set Filter MeasureTheory Topology
open scoped ContDiff Classical
set_option autoImplicit false

/-- One prescribed differential in the uniform norm on S. The remainder
estimate is required uniformly in x, even at a boundary point of S.
No continuity or differentiability is inferred from a totalized derivative. -/
def UniformFirst {ι F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (S : Set ι) (f : ℝ → ι → F) (v : ι → F) :=
  (∀ x ∈ S, HasDerivAt (fun a => f a x) (v x) 0) ∧
  ∀ ε > (0 : ℝ), ∀ᶠ a in 𝓝 (0 : ℝ), ∀ x ∈ S,
    ‖f a x - f 0 x - a • v x‖ ≤ ε*|a|

/-- The same bound covers the field and its first directional derivative.
The little-o modulus may depend on the base and the direction. -/
def FirstBound {ι F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (S : Set ι) (f : ℝ → ι → F) (b : ℝ) :=
  ∃ v, UniformFirst S f v ∧ ∀ x ∈ S, ‖f 0 x‖ ≤ b ∧ ‖v x‖ ≤ b

/-- Real mixed jets on a physical product of time, space and/or amplitude.
Use only in conjunction with smooth real slices. -/
def FirstJet {X F : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (S : Set X) (f : ℝ → X → F)
    (k : ℕ) (b : ℝ) :=
  FirstBound S (fun a => iteratedFDeriv ℝ k (f a)) b

end Corner
