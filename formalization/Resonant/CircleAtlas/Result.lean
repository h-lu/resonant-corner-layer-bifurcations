module
public import Resonant.CircleAtlas.Criterion

public section
namespace Corner
open Set Filter MeasureTheory Topology
open scoped ContDiff Classical
set_option autoImplicit false
variable {N : ℕ}

theorem curveEndpoints (v : Normal) (hv : Calibrated v) (d : Data 2) (hd : Geometry d)
    (hc : IsConnected d.surface) : PlaneEnds v d := by
  exact PhaseLift.curve CircleAtlas.criterion hv hd hc

end Corner
