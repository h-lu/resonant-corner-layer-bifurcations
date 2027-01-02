module
public import Resonant.ExtractWave.Pullback
public import Resonant.TubeChart.Inputs

public section
namespace Corner
open Set Filter MeasureTheory Topology
open scoped ContDiff Classical
set_option autoImplicit false

theorem curveTransfer (v : Normal) (hv : Calibrated v) (d : Data 2) (hd : Geometry d)
    (D : Set (E 2)) (hD : Label d D) (hne : D.Nonempty)
    (U : Family 2) (hU : Reference v d D U) : PlaneSystems v d D U := by
  obtain ⟨_,_⟩ := hne
  intro r M P₀ hp hm b hb
  exact ExtractWave.transfer (TubeChart.plane_assembly hv hd hD hU hp hm hb)

theorem torusTransfer (v : Normal) (hv : Calibrated v) (d : Data 3) (hd : Geometry d)
    (D : Set (E 3)) (hD : Label d D) (hne : D.Nonempty)
    (U : Family 3) (hU : Reference v d D U) : TorusSystems v d D U := by
  obtain ⟨_,_⟩ := hne
  intro r M f ρ g P₀ hp hm b hb
  exact ExtractWave.transfer (TubeChart.toroidal_assembly hv hd hD hU hp hm hb)

end Corner
