module
public import Resonant.SpinDone.Shapes
public import Resonant.Profiles

public section
namespace Corner
open Set Filter MeasureTheory Topology
open scoped ContDiff Classical
set_option autoImplicit false

theorem torusPersistence : ∃ v : Normal, Calibrated v ∧ TorusTheorems v := by
  obtain ⟨v,hv⟩ := normalProfiles
  exact ⟨v,hv.1,SpinDone.results hv.1⟩

end Corner
