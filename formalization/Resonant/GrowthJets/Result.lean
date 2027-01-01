module
public import Resonant.GrowthJets.Controls

public section
namespace Corner
open Set Filter MeasureTheory Topology
open scoped ContDiff Classical
set_option autoImplicit false
variable {N : ℕ}

theorem compactLocality (v : Normal) (hv : Calibrated v) (S : Set (Data N))
    (hs : SmoothCompactData S) (U V : Refs N)
    (hU : ∃ Y W χ χb b, ReferenceBounds v S Y U W χ χb b)
    (hV : ∃ Y W χ χb b, ReferenceBounds v S Y V W χ χb b) :
    UniformLocalSpectrum S U V := by
  obtain ⟨Y,W,h⟩ := hU
  obtain ⟨Y',W',h'⟩ := hV
  exact GrowthJets.locality (v := v) ⟨hs,hv,Y,W,h⟩ ⟨hs,hv,Y',W',h'⟩

end Corner
