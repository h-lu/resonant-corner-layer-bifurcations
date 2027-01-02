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

section -- Corner.Basic

abbrev E (N : ℕ) := EuclideanSpace ℝ (Fin N)

abbrev Field (N : ℕ) := E N → ℝ

def Smooth (S : Set (E N)) (f : Field N) := ∀ x ∈ S, ContDiffAt ℝ ∞ f x

def Lap (f : Field N) : Field N := Laplacian.laplacian f
end

/-- Lemma 9.2. Interior continuation, with no boundary hypothesis. -/
theorem continuation (hN : 2 ≤ N) (Ω : Set (E N)) (ho : IsOpen Ω) (hc : IsConnected Ω)
    (V w : Field N) (hv : Smooth Ω V) (hw : ∀ x ∈ Ω, ContDiffAt ℝ 2 w x)
    (he : ∀ x ∈ Ω, -Lap w x + V x*w x = 0)
    (hz : ∃ U, IsOpen U ∧ U.Nonempty ∧ U ⊆ Ω ∧ EqOn w 0 U) : EqOn w 0 Ω := by
  sorry

end Corner
