module
public import Resonant.Zoom.Converse

/-! The sharp rate, its converse, and the recovery of the component label. -/
public section
namespace Corner
open Set Filter MeasureTheory Topology
set_option autoImplicit false
variable {N : ℕ}

theorem profileRecovery (v : Normal) (hv : Calibrated v) (d : Data N) (hd : Geometry d)
    (R : Set (E N) → Family N) (hR : References v d R)
    (M : ℕ) (θ : ℝ) (ho : Orders M θ) :
    (∀ B > 0, Automatic d R B M θ) ∧ (∀ᶠ B in atTop, Converse d R B M θ) :=
  ⟨fun B _ => Zoom.automatic hd hv hR B ho,Zoom.converse hd hv hR ho⟩

end Corner
