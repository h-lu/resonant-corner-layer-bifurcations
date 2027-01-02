module
public import Resonant.FibreDone.Solver
public import Resonant.Profiles

public section
namespace Corner
open Set Filter MeasureTheory Topology
open scoped ContDiff Classical
set_option autoImplicit false

theorem invariantLifts (j : ℕ) (hj : 1 ≤ j) :
    ∃ v : Normal, Calibrated v ∧
      (∀ d : Data 2, Geometry d → HalfSpace d → Lifted v d j) ∧
      (∀ f, TorusFamily f → (∀ ρ ∈ f.I, ∀ t, 0 < f.γ ρ t 1) → LiftShapes v f j) := by
  obtain ⟨v,hv⟩ := normalProfiles
  exact ⟨v,hv.1,FibreSite.curves hv.1 hj (FibreDone.solver hv.1 hj 1),
    FibreSite.tori hv.1 hj (FibreDone.solver hv.1 hj 2)⟩

end Corner
