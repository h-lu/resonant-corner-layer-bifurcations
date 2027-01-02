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

def Tail (f : Line) :=
  ∀ j : ℕ, ∀ b > (0 : ℝ), ∃ C > 0, ∃ R > 0, ∀ s : ℝ, R < |s| →
    |iteratedDeriv j f s| ≤ C * Real.exp (-b * |s|)

def ProfileLaws (v : Normal) :=
  Calibrated v ∧ (∀ V, Matched V ↔ V = v.lower ∨ V = v.upper) ∧
  (∀ s, v.lower s < v.upper s) ∧
  (∀ V, Matched V → ContDiff ℝ ∞ V ∧ Function.Even V ∧ StrictMonoOn V (Ioi 0) ∧
    Tail (fun s => V s - |s|)) ∧ Tail v.φ ∧ (∃ b > 0, First v.upper b) ∧
  (∀ w, LineMode v.lower (-v.a) w → w = v.φ ∨ w = -v.φ) ∧
  ∃ b > 0, (∃ w, LineMode v.lower b w) ∧
    ∀ c w, LineMode v.lower c w → c ≠ -v.a → b ≤ c
end

/-- Lemma 2.1. Entire profiles and the two spectral signs. -/
theorem normalProfiles : ∃ v : Normal, ProfileLaws v := by
  sorry

end Corner
