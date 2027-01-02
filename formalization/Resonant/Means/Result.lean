module
public import Resonant.Density.Density

public section
namespace Corner
open Set Filter MeasureTheory Topology
open scoped ContDiff Classical
set_option autoImplicit false
variable {N : ℕ}

theorem genericMeans (v : Normal) (hv : Calibrated v) (d : Data N) (hd : Geometry d)
    (D : Set (E N)) (hD : Label d D) (hne : D.Nonempty) (U : Family N)
    (hU : Reference v d D U) (H : ℕ → ℝ) (L γ : ℝ) (hmode : Isolated d U H L γ 2)
    (r : ℝ) (hr : r ∈ Ioo 0 d.r₀) : Typical d D U H L r := by
  exact Recurrence.of_dense (B := ⟨d,hd⟩) hv hD hne hU hmode hr
    (Density.density ⟨d,hd⟩ hv hD hU hmode hr)

end Corner
