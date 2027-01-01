module
public import Resonant.PoleTest.Exclude

public section
namespace Corner
open Set Filter MeasureTheory Topology
open scoped ContDiff Classical
set_option autoImplicit false
variable {N : ℕ}

theorem torusModes (v : Normal) (hv : Calibrated v) (f : Revolution) (hf : TorusFamily f) :
    TorusAnalysis v f := by
  exact PoleTest.analysis hv hf

end Corner
