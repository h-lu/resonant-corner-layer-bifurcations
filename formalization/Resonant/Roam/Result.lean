module
public import Resonant.Roam.Construction
public import Resonant.Mobile.Fixed

public section
namespace Corner
open Set Filter MeasureTheory Topology
open scoped ContDiff Classical
set_option autoImplicit false
variable {N : ℕ}

theorem movingReferences (v : Normal) (hv : Calibrated v) (S : Set (Data N))
    (hs : SmoothCompactData S) (Y : Directions N) (hy : UniformDirections S Y) :
    CompactReferences v S Y := by
  exact Roam.moving hv hs hy

theorem compactReferences (v : Normal) (hv : Calibrated v) (d : Data N)
    (S : Set (Data N)) (hs : CompactData d S)
    (Y : Set (Field N)) (hy : BoundedDirections d Y) :
    CompactReferences v S (fun _ => Y) := by
  exact Mobile.fixed_of_moving hs hy (movingReferences v hv)

end Corner
