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
end

section -- Corner.PhysicalForms
local instance LineDomain._proof_1 : Nat.AtLeastTwo (1 + 1) := Nat.instAtLeastTwoHAddOfNat 1

structure LineJet where
  val : Line
  slope : Line

def LineDomain (f : LineJet) :=
  MemLp f.val 2 volume ∧ MemLp f.slope 2 volume ∧
  Integrable (fun s => |s| * (f.val s)^2) ∧
  ∀ w : Line, ContDiff ℝ ∞ w → HasCompactSupport w →
    (∫ s, f.val s * deriv w s + f.slope s * w s) = 0

def LineJet.same (f g : LineJet) :=
  f.val =ᵐ[volume] g.val ∧ f.slope =ᵐ[volume] g.slope

def lineJet (f : Line) : LineJet := ⟨f, deriv f⟩

def lineForm (V : Line) (f g : LineJet) :=
  ∫ s, f.slope s * g.slope s + 2*V s*f.val s*g.val s

def WeakLineMode (V : Line) (l : ℝ) (f : LineJet) :=
  LineDomain f ∧ (∫ s, (f.val s)^2) = 1 ∧
    ∀ w, LineDomain w → lineForm V w f = l * ∫ s, w.val s * f.val s

def LineSpectrum (V : Line) :=
  (∀ l w, LineMode V l w → WeakLineMode V l (lineJet w)) ∧
  (∀ l f, WeakLineMode V l f → ∃ w, LineMode V l w ∧ f.same (lineJet w)) ∧
  ∃ l : ℕ → ℝ, ∃ w : ℕ → Line, Monotone l ∧ Tendsto l atTop atTop ∧
    (∀ i, LineMode V (l i) (w i)) ∧ (∀ i j, i ≠ j → (∫ s, w i s * w j s) = 0) ∧
    ∀ f : Line, MemLp f 2 volume → ∀ ε > (0 : ℝ), ∃ n : ℕ, ∃ a : Fin n → ℝ,
      (∫ s, (f s - ∑ i, a i*w i.val s)^2) < ε^2
end

/-- §2. Classical modes and the confining form after any positive dilation. -/
theorem lineSpectrum (V : Line) (hV : Matched V) (κ : ℝ) (hκ : 0 < κ) :
    LineSpectrum (fun s => κ^(2/3 : ℝ) * V (κ^(1/3 : ℝ)*s)) := by
  sorry

end Corner
