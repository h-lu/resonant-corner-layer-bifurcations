module
public import Resonant.Separation.Assembly

public section
namespace Corner
open Set Filter MeasureTheory Topology
open scoped ContDiff Classical
set_option autoImplicit false
variable {N : ℕ}

theorem dataSeparation {ι : Type} (Ω : Set (E N)) (ho : Domain Ω) (hN : 2 ≤ N)
    (H : ℕ → ℝ) (hh : Down H) (L A₀ T p : ℝ)
    (hL : 0 < L) (hA : 0 < A₀) (hT : 0 < T) (hp : 0 < p)
    (f : ℕ → ι → RealPath N) (hreal : RealPaths Ω H L A₀ T p f) :
    ∃ b > (0 : ℝ), ∀ᶠ P₀ in atTop, p < P₀ ∧
      ∃ χ F, SpectralPaths H L T P₀ b f χ F := by
  -- The estimates work at arbitrary real gap, moment and amplitude powers.
  let _positivePowers := And.intro hL (And.intro hA hT)
  obtain ⟨d,hΩ,hd⟩ := Round.exists_geometry ho hN
  rw [← hΩ] at hreal
  exact Separation.complete (N := N) ⟨d,hd⟩ hh hp hreal

end Corner
