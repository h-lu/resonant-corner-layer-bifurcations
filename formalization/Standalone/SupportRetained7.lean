module
public import Mathlib

/-! Self-contained statement of the supporting results below. The definitions
follow the corresponding Corner modules. Only the listed goals are open. -/
@[expose] public noncomputable section
namespace Corner
open Set Filter MeasureTheory Topology
open scoped ContDiff Classical InnerProductSpace
set_option autoImplicit false
variable {N : ℕ}

-- Local instances retain the names and terms of proofs from the separate modules.
section -- Corner.Waves
local instance Coefficients._proof_1 : Nat.AtLeastTwo (3 + 1) := Nat.instAtLeastTwoHAddOfNat 3

def cubicField (B C : ℝ) (z : ℂ × ℂ) : ℂ × ℂ :=
  (z.1 * (B*‖z.1‖^2+C*‖z.2‖^2 : ℝ), z.2 * (B*‖z.2‖^2+C*‖z.1‖^2 : ℝ))

def UnitPair (z : ℂ × ℂ) := ‖z.1‖^2+‖z.2‖^2 = 1

def CubicDegree (B C : ℝ) :=
  (∀ z, UnitPair z →
    let a := cubicField B C z
    let p := ‖z.1*z.2‖^2
    ‖a.1‖^2+‖a.2‖^2 = B^2*(1-4*p)+(B+C)^2*p) ∧
  ∃ H : ℝ → (ℂ × ℂ) → ℂ × ℂ, ContinuousOn (Function.uncurry H)
    (Icc 0 1 ×ˢ {z | UnitPair z}) ∧
    ∀ z, UnitPair z → H 0 z = cubicField B C z ∧ H 1 z = z ∧ ∀ t ∈ Icc 0 1, H t z ≠ 0
end

/-- §12.2, (12.1). A degree-one certificate for the two complex amplitudes. -/
theorem twoPairDegree (B C : ℝ) (hb : 0 < B) (hc : B+C ≠ 0) :
    CubicDegree B C := by
  sorry

end Corner
