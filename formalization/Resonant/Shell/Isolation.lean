module
public import Resonant.ShellCube.Result
public import Resonant.Shell.Transfer

public section
namespace Corner
open Set Filter MeasureTheory Topology
open scoped ContDiff Classical
set_option autoImplicit false
variable {N : ℕ}

theorem isolateZonal (v : Normal) (hv : Calibrated v) (hN : 3 ≤ N)
    (k : ℕ) (I : ℝ) (χ : Line) (hs : SeedOK v N k I χ) :
    Splitting v N k I χ ∧ Gaunt N ∧ ZonalTransfer v N k I χ := by
  exact ⟨ShellCube.splitting hN hv hs,GauntCalc.gaunt hN,Shell.zonal_transfer hv (by omega)⟩

end Corner
