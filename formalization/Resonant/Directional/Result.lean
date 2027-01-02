module
public import Resonant.Directional.Reduction

public section
namespace Corner
open Set Filter MeasureTheory Topology
open scoped ContDiff Classical
set_option autoImplicit false
variable {N : ℕ}

theorem singleMode (v : Normal) (hv : Calibrated v) (d : Data N) (hd : Geometry d)
    (D : Set (E N)) (hD : Label d D) (hne : D.Nonempty) (U : Family N)
    (hU : Reference v d D U) (H : ℕ → ℝ) (L A₀ : ℝ)
    (hmode : Isolated d U H L A₀ 1) : JointScalarReduction d D U H L A₀ := by
  obtain ⟨_,_⟩ := hne
  exact Directional.jointReduction (N := N) ⟨d,hd⟩ hv hD hU hmode

end Corner
