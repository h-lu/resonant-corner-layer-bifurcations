module
public import Resonant.PlaneIndex.Sum
public import Resonant.Profiles

public section
namespace Corner
open Set Filter MeasureTheory Topology
open scoped ContDiff Classical
set_option autoImplicit false

theorem planePersistence (d : Data 2) (hd : Geometry d) :
    ∃ v : Normal, Calibrated v ∧ PlaneResults v d := by
  obtain ⟨v,hv⟩ := normalProfiles
  exact ⟨v,hv.1,PlaneIndex.results hv.1 hd⟩

end Corner
