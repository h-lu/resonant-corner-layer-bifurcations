module
public import Resonant.FibreShape.Field
public import Resonant.FibreModel.Pole

@[expose] public noncomputable section
namespace Corner
open Set Filter Topology MeasureTheory
open scoped ContDiff Classical RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
namespace ShapeExpansion
open ShapeStrip (AxialBlock)
set_option linter.concreteInstances false
variable [warp : FibreGauge.Warp] {v : Normal} {P : Revolution} {B : AxialBlock v P} {ρ : ℝ}

theorem axial_one (hr : ρ ∈ interior B.K) :
    AxialOnePair v (B.Y ρ) (B.levels ρ) (ShapeFrame.axial_waves B ρ) :=
  Carrier.axial_one_pair B.cal (B.torus (interior_subset hr)).1
    (axial_waves hr) (B.bound (interior_subset hr))

theorem axial_low (hr : ρ ∈ interior B.K) : SlowSpan.AxialPositive v (B.Y ρ) := by
  have h := (B.torus (interior_subset hr)).2.1
  have hw := axial_waves hr
  obtain ⟨S,H⟩ := SlowWindow.axial_estimates hr
  exact SlowSign.axial_positive H h hw (SlowWindow.zero H h hw)

end ShapeExpansion

end Corner
