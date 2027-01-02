module
public import Resonant.SmallEnergy.Coercive

@[expose] public noncomputable section
namespace Corner.SmallEnergy
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip Rayleigh Rungs
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {a b h t x z r s c C ρ ε δ γ η d₀ A D B : ℝ} {S : Scale} {i j : Axis} {l k m n N : ℕ}
  {q p : Meridian.Index} {σ : Bool} {u w y f g : graph S.A} {T : Op S}
  {W : Submodule ℂ (graph S.A)} {P : Problem S}
open GroundBand
open SmallBand
open Carrier (Circular)
variable {U V : Wave} {F G : Line} {d d₁ d₂ : ℝ → ℂ} {e e₁ e₂ : Meridian.H}
open GroundSlice

def cap (S : Scale) (γ C D : ℝ) :=
  1 + Real.sqrt (limitWeight S) + D * Real.sqrt (budget S γ C D) +
    Real.sqrt (budget S γ C D / (6*margin S γ))

structure Sizes (M : Cylinder) (h A : ℝ) (f w : graph S.A) : Prop where
  one : 1 ≤ A
  first : Real.sqrt (Rungs.weight M h f) ≤ A
  full : Real.sqrt (Rungs.weight M h (f+w)) ≤ A
  other : Real.sqrt (Rungs.weight M h w) ≤ A*h
  angle : ‖X S.A f‖ ≤ A

lemma State.sizes (H : State v S M h m γ C D f w) :
    Sizes M h (cap S γ C D) f w := by
  have h₁ := Real.sqrt_nonneg (limitWeight S)
  have h₂ := mul_nonneg H.size.le (Real.sqrt_nonneg (budget S γ C D))
  have h₃ := Real.sqrt_nonneg (budget S γ C D / (6 * margin S γ))
  have he : Real.sqrt (limitWeight S) ≤ cap S γ C D := by
    unfold cap
    linarith only [h₂,h₃]
  refine ⟨?_,(Real.sqrt_le_sqrt H.ground_le).trans he,(Real.sqrt_le_sqrt H.total).trans he,
    (Real.sqrt_le_sqrt H.remainder).trans ?_,H.angular.trans ?_⟩
  · unfold cap
    linarith only [h₁,h₂,h₃]
  · rw [Real.sqrt_mul' _ (sq_nonneg h),Real.sqrt_sq H.hpos.le]
    refine mul_le_mul_of_nonneg_right ?_ H.hpos.le
    unfold cap
    linarith only [h₁,h₂]
  unfold cap
  linarith only [h₁,h₃]

lemma norm_value (M : Cylinder) (h : ℝ) (u : graph S.A) :
    ‖J S.A u‖ ≤ Real.sqrt (Rungs.weight M h u) :=
  Real.le_sqrt_of_sq_le (mass_weight M h u)

lemma Sizes.small (H : Sizes M h A f w) : ‖J S.A w‖ ≤ A*h :=
  (norm_value M h w).trans H.other

end Corner.SmallEnergy
