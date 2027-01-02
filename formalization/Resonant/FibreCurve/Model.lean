module
public import Resonant.FibreCurve.Rate

@[expose] public noncomputable section
namespace Corner
open Set Filter Topology MeasureTheory
open scoped ContDiff Classical RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
def AxialPlaneModel (v : Normal) (d : Data 2) (D : Set (Corner.E 2)) (M : Cylinder) :=
  ModelSmooth M ∧ M.toroidal = false ∧ InjOn M.γ (Ico 0 period) ∧ Set.range M.γ = D ∧
  (∀ x, M.n x = d.normal (M.γ x) ∧ M.a x = (d.κ (M.γ x))^(-1/3 : ℝ)) ∧
  ∃ N a T U W P G, FibreCurve.Trace v (a : Data N) T U W M P G

variable {v : Normal} {d : Data 2} {D : Set (Corner.E 2)} {M : Cylinder}

lemma Envelope.axial_first_symbol
  (_hv : Calibrated v) (_hd : Geometry d) (_hD : Label d D) (hm : AxialPlaneModel v d D M) : Envelope.Symbolic 2 (fun x z => M.first z x) := by
  obtain ⟨_,_,_,_,_,_,_,H⟩ := hm.2.2.2.2.2
  exact H.first_symbol

lemma Band.axial_plane
  (_hv : Calibrated v) (_hd : Geometry d) (_hD : Label d D) (hm : AxialPlaneModel v d D M) : Band.Tube v M := by
  obtain ⟨_,_,_,_,_,_,_,H⟩ := hm.2.2.2.2.2
  exact H.tube

lemma Shear.axial_potential_lin
  (_hv : Calibrated v) (_hd : Geometry d) (_hD : Label d D) (hm : AxialPlaneModel v d D M) :
    Shear.Lin (fun q => Strip.fV M q.h q.p - Band.main v q) 0
      (fun q => Envelope.potential M q.p.2 q.p.1) := by
  obtain ⟨_,_,_,_,_,_,_,H⟩ := hm.2.2.2.2.2
  exact H.linear

lemma FormSpeed.axial_difference_tame
  (_hv : Calibrated v) (_hd : Geometry d) (_hD : Label d D) (hm : AxialPlaneModel v d D M) : FormSpeed.Tame (FormSpeed.difference v M) := by
  obtain ⟨_,_,_,_,_,_,_,H⟩ := hm.2.2.2.2.2
  exact H.tame

lemma TubeJets.axial_plane
  (_hv : Calibrated v) (_hd : Geometry d) (_hD : Label d D) (hm : AxialPlaneModel v d D M) {ι : Type} (R : Away.Regime ι) :
    TubeJets.Controlled R (fun i => Strip.pot M (R.h i)) := by
  obtain ⟨_,_,_,_,_,_,_,H⟩ := hm.2.2.2.2.2
  exact H.controlled R

lemma Peel.axial_difference
  (_hv : Calibrated v) (_hd : Geometry d) (_hD : Label d D) (hm : AxialPlaneModel v d D M) : Peel.Jet (fun q => FormSpeed.difference v M q.h q.p) := by
  obtain ⟨_,_,_,_,_,_,_,H⟩ := hm.2.2.2.2.2
  exact H.jets

end Corner
