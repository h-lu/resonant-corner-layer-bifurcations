module
public import Resonant.PulsePool.Result

public section
namespace Corner
open Set Filter MeasureTheory Topology
open scoped ContDiff Classical
set_option autoImplicit false
variable {N : ℕ}

theorem prescribeFromMode (v : Normal) (hv : Calibrated v) (d : Data N) (hd : Geometry d)
    (D : Set (E N)) (hD : Label d D) (hne : D.Nonempty) (U : Family N)
    (hU : Reference v d D U) (H : ℕ → ℝ) (L γ : ℝ) (hmode : Isolated d U H L γ 2) :
    Control v d D U H L := by
  exact PulseRefs.prescribe hv hd hD hne hU hmode (PulsePool.construct hv hd hD)

end Corner
