module
public import Resonant.SliceForm.Global

public section
namespace Corner
open Set
set_option autoImplicit false
variable {N : ℕ}

theorem referenceSpeed (v : Normal) (hv : Calibrated v) (d : Data N) (hd : Geometry d)
    (D : Set (E N)) (hD : Label d D) (hne : D.Nonempty) (U : Family N)
    (hU : Reference v d D U) : Speed v d D U := by
  -- The fibre estimate also covers points on components outside the label.
  clear hne
  obtain ⟨T⟩ := Outside.collar hd
  exact Velocity.speed hv hd T hD hU (SliceForm.remainder hv hd T hD hU)

end Corner
