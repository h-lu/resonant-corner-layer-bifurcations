module
public import Resonant.Shell.Isolation
public import Resonant.Shell.Exterior

public section
namespace Corner
open Set Filter MeasureTheory Topology
open scoped ContDiff Classical
set_option autoImplicit false
variable {N : ℕ}

theorem arbitraryExterior (v : Normal) (hv : Calibrated v) (d : Data N)
    (hd : Geometry d) (hN : 3 ≤ N) (k : ℕ) (I : ℝ) (χ : Line)
    (hjet : SphereJets v d k I χ) : SphericalExtension v d k I χ := by
  exact Shell.exterior hv hd (by omega) hjet (isolateZonal v hv hN k I χ hjet.1).1

end Corner
