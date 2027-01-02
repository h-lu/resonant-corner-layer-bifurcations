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

section -- Corner.Tools
local instance Division._proof_1 : Nat.AtLeastTwo (1 + 1) := Nat.instAtLeastTwoHAddOfNat 1

def ShiftedSolve (V f u : Line) (b : ℝ) :=
  ContDiff ℝ 2 u ∧ Integrable (fun s => (u s)^2) ∧ ∀ s, A V u s + b*u s = f s

def ResolventMoment (v : Normal) (t b : ℝ) :=
  ∃ w, ShiftedSolve v.lower (fun s => (v.φ s)^2) w (t*v.a) ∧
    Integrable (fun s => (v.φ s)^2*w s) ∧ b = ∫ s, (v.φ s)^2*w s

def NormalSign (v : Normal) :=
  let q₀ := ∫ s, (v.φ s)^3
  0 < q₀ ∧ ∃ J : Line, (∀ t : ℝ, 0 ≤ t → t ≠ 1 → ResolventMoment v t (J t)) ∧
    2*J 0+J 4 ≤ -(29*q₀^2)/(24*v.a)
end

/-- Lemma 10.2. The line resolvent pairings, including the sign constant. -/
theorem cubicSign (v : Normal) (hv : Calibrated v) : NormalSign v := by
  sorry

end Corner
