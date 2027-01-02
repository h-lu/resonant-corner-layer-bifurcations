module
public import Resonant.PairAtlas.Shapes
public import Resonant.PoleTest.Result

public section
namespace Corner
open Set Filter MeasureTheory Topology
open scoped ContDiff Classical
set_option autoImplicit false
variable {N : ℕ}

theorem torusEndpoints (v : Normal) (hv : Calibrated v) (f : Revolution) (hf : TorusFamily f) :
    ShapeEnds v f := by
  exact PairAtlas.shapes hv hf (torusModes v hv f hf)

end Corner
