module
public import Resonant.Packets.Weak

public section
namespace Corner
open Set Filter MeasureTheory Topology
open scoped ContDiff Classical
set_option autoImplicit false
variable {N : ℕ}

theorem cylinderSpectrum (v : Normal) (hv : Calibrated v) (r : ℕ) (M : Fin r → Cylinder)
    (hs : ∀ i, ModelSmooth (M i)) :
    MeridianCore ∧ ∀ᶠ h in 𝓝[>] (0 : ℝ),
      (∀ i, CylinderSpectrum v (M i) h) ∧ PacketCore v M h := by
  exact Packets.all hv hs

end Corner
