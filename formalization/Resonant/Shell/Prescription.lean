module
public import Resonant.Shell.Isolation
public import Resonant.ShellFinal.Result

public section
namespace Corner
open Set Filter MeasureTheory Topology
open scoped ContDiff Classical
set_option autoImplicit false
variable {N : ℕ}

theorem prescribedShell (N : ℕ) (hN : 3 ≤ N) (U : Set (Field N)) (hU : Near (shell N) 0 U) :
    ∃ v : Normal, Calibrated v ∧ ShellFamily v N U := by
  exact ShellFinal.prescribed hN hU fun v hv k I χ hs => (isolateZonal v hv hN k I χ hs).1

end Corner
