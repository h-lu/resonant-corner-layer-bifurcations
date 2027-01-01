module
public import Resonant.Optic.Sharp
public import Resonant.WeightRank.Reduction

public section
namespace Corner
open Set Filter MeasureTheory Topology
open scoped ContDiff Classical
set_option autoImplicit false
variable {N : ℕ}

theorem lowComparison (v : Normal) (hv : Calibrated v) (d : Data N) (hd : Geometry d)
    (D : Set (E N)) (hD : Label d D) (U : Family N) (hU : Reference v d D U)
    (W : Coeff N) (hW : Expansion v d D U W) : Comparison v d D U W := by
  exact WeightRank.reduce hv hd hD hU hW Optic.sharp

end Corner
