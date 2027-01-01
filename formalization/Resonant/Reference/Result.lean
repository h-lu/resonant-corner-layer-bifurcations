module
public import Resonant.Reference.Expansion
public import Resonant.Reference.Composite
public import Resonant.Reference.Weights

/-! Proposition 3.1. The family is constructed separately for each label,
before any selection of exact solutions or parameter windows. -/
public section
namespace Corner
open Set RefBuild
open scoped Classical
set_option autoImplicit false
variable {N : ℕ} {v : Normal} {d : Data N} {D : Set (E N)}

lemma RefBuild.single_reference (hv : Calibrated v) (hd : Geometry d) (hD : Label d D) :
    ∃ f, Reference v d D f := by
  obtain ⟨T,W,f,hw,hf⟩ := preliminary_exists hd hv hD
  exact ⟨f,hf.smooth,hf.flat,hf.weights hd hw,⟨central T W,hf.expansion hd hD hw⟩,
    hf.composite hd hv hD hw⟩

theorem referenceExists (v : Normal) (hv : Calibrated v) (d : Data N) (hd : Geometry d) :
    ∃ R, References v d R := by
  let R := fun D => if hD : Label d D then (single_reference hv hd hD).choose else 0
  refine ⟨R,fun D hD => ?_⟩
  rw [show R D = _ from dite_eq_left hD]
  exact (single_reference hv hd hD).choose_spec

end Corner
