module
public import Resonant.Locality.Comparison

public section
namespace Corner
open Set Filter MeasureTheory Topology
open scoped ContDiff Classical
set_option autoImplicit false
variable {N : ℕ}

theorem jetLocality (v : Normal) (hv : Calibrated v) (d e : Data N)
    (hd : Geometry d) (he : Geometry e) (D : Set (E N)) (hne : D.Nonempty)
    (hD : Label d D) (hE : Label e D) (hq : JetEq D d.q e.q)
    (hp : JetEq D (Lap d.p) (Lap e.p)) (U V u w : Family N)
    (hU : Reference v d D U) (hV : Reference v e D V)
    (S : Set ℝ) (hu : LocalChoice S d D U u) (hw : LocalChoice S e D V w) :
    LocalSpectrum S d e D U V u w := by
  -- The confinement and comparison lemmas also cover an empty lower label.
  obtain ⟨_,_⟩ := hne
  have hh : Locality.Linked v d e D U V := ⟨hd,he,hD,hE,hq,hp,hU,hV⟩
  obtain ⟨a,ha,ha'⟩ := Locality.confine hd hv hD hU
  obtain ⟨b,hb,hb'⟩ := Locality.confine he hv hE hV
  have h₁ : Locality.Site v ⟨d,hd⟩ D U u S a := ⟨hD,hU,hu,ha,ha'⟩
  have h₂ : Locality.Site v ⟨e,he⟩ D V w S b := ⟨hE,hV,hw,hb,hb'⟩
  let c := min (min a b) (1/2)
  have hc : 0 < c := by unfold c; positivity
  have h : Locality.Bridge v ⟨d,hd⟩ ⟨e,he⟩ D U V u w S c :=
    ⟨hv,hh,h₁.lower hc ((min_le_left ..).trans (min_le_left ..)),
      h₂.lower hc ((min_le_left ..).trans (min_le_right ..))⟩
  exact h.local_spectrum (min_le_right ..)

end Corner
