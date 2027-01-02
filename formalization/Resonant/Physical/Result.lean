module
public import Resonant.Physical.Boundary

/-! The R2 statement for the two Neumann spectra, including the
variational-to-classical implication at finite regularity. -/
public noncomputable section
namespace Corner
open Set Filter MeasureTheory Topology Physical
open scoped ContDiff Classical
set_option autoImplicit false
variable {N : ℕ}

theorem physicalSpectrum (d : Data N) (hd : Geometry d) (U : Family N) (h : ℝ)
    (hh : 0 < h) (hu : ∀ x ∈ d.closed, ContDiffAt ℝ 2 (U h) x)
    (b : Field N) (hb : Smooth d.closed b) (hpos : ∀ x ∈ d.closed, 0 < b x)
    (c : Line) (hc : 0 < c h) :
    CompactEmbedding d ∧ PhysicalSpectrum d U b c h := by
  let s : Setup d U h b c := ⟨hd,hh,hu,hb,hpos,hc⟩
  obtain ⟨A⟩ := expansion s
  obtain ⟨D⟩ := expansion s.plain
  obtain ⟨e,he,hv⟩ := A.realize
  obtain ⟨g,hg,hw⟩ := D.realize
  have ho := A.ortho_fields hv
  have hq := D.ortho_fields hw
  exact ⟨compact_embedding hd,(fun _ _ => forward hd hh hb hpos),s.reverse,
    ⟨A.val,e,A.mono,A.limit,he,ho,A.approx hv⟩,D.unique_ordered hg hq,
    (fun _ _ => mode_iff),A.inertia D he ho hg hq⟩

end Corner
