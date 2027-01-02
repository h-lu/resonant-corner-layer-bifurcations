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
section -- Corner.Normal

abbrev Line := ℝ → ℝ

def Matched (V : Line) :=
  ContDiff ℝ 2 V ∧ (∀ s, -iteratedDeriv 2 V s + (V s)^2 = s^2) ∧
    ∃ C > 0, ∀ s, |V s - abs s| ≤ C

def A (V w : Line) (s : ℝ) := -iteratedDeriv 2 w s + 2 * V s * w s

def LineMode (V : Line) (b : ℝ) (w : Line) :=
  ContDiff ℝ 2 w ∧ Integrable (fun s => (w s)^2) ∧ (∫ s, (w s)^2) = 1 ∧
    ∀ s, A V w s = b * w s

def First (V : Line) (b : ℝ) :=
  (∃ w, LineMode V b w) ∧ ∀ c w, LineMode V c w → b ≤ c

structure Normal where
  lower : Line
  upper : Line
  φ : Line
  a : ℝ

def Calibrated (v : Normal) :=
  Matched v.lower ∧ Matched v.upper ∧ v.lower 0 < 0 ∧ 0 < v.upper 0 ∧ 0 < v.a ∧
  First v.lower (-v.a) ∧ LineMode v.lower (-v.a) v.φ ∧ ∀ s, 0 < v.φ s
end

section -- Corner.Sphere
local instance Moment._proof_1 : Nat.AtLeastTwo (1 + 1) := Nat.instAtLeastTwoHAddOfNat 1

def PolynomialGrowth (u : Line) :=
  ∃ C > 0, ∃ k : ℕ, ∀ s : ℝ, |u s| ≤ C*(1+|s|)^k

def Moment (v : Normal) (k : ℕ) (I : ℝ) :=
  I ≠ 0 ∧ ∃ Y : Line, ContDiff ℝ ∞ Y ∧ PolynomialGrowth Y ∧
    (∀ s, A v.lower Y s = s^k) ∧ Integrable (fun s => (v.φ s)^2 * Y s) ∧
    I = 2 * ∫ s, (v.φ s)^2 * Y s
end

/-- §8, (8.1). Nonvanishing even moments of unbounded orders. -/
theorem largeMoments (v : Normal) (hv : Calibrated v) (m : ℕ) :
    ∃ k : ℕ, m ≤ k ∧ Even k ∧ ∃ I, Moment v k I := by
  sorry

end Corner
