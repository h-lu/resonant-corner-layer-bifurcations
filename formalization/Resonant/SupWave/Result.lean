module
public import Resonant.SupWave.Expansion
public import Resonant.Carrier.Models
public import Resonant.Curve.Smooth

public section
namespace Corner
open Set Filter MeasureTheory Topology
open scoped ContDiff Classical
set_option autoImplicit false
variable {N : ℕ}

theorem curveModes (v : Normal) (hv : Calibrated v) (d : Data 2) (hd : Geometry d)
    (D : Set (E 2)) (hD : Label d D) (hc : IsConnected D) :
    ∃ M L ψ, PlaneModel v d D M ∧ Waves v M L ψ ∧ CentersLaw v M L ∧
      OnePair v M L ψ := by
  obtain ⟨M,hm⟩ := Curve.model hv hd hD hc
  obtain ⟨L,hl⟩ := Azimuth.exists_levels hv hm.1
  obtain ⟨ψ,hw⟩ := SupWave.waves hv hd hD hm hl
  exact (Carrier.curve_iff hv hd hD).mpr ⟨M,L,ψ,hm,hw⟩

end Corner
