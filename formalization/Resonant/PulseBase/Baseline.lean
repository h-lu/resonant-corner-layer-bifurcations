module
public import Resonant.PulseBase.Center
public import Resonant.FiniteMean.Bulk

@[expose] public noncomputable section
namespace Corner.PulseBase
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 480000
open Outside Physical RefBuild NormalODE
variable {N i j k n l : ℕ} {d : Data N} {x y z : E N} {v : Normal}
  {D E' K O S : Set (E N)} {p q ρ φ : Field N} {A B W : Coeff N}
  {T : Collar d} {L : Layout d} {U V F : Family N} {h t a b s r : ℝ} {χ χb : Line}
  {Y Z : E N → Line}

/-- The boundary layout and both cutoffs are chosen before the label. -/
structure Prepared (v : Normal) (d : Data N) (D : Set (E N)) (L : Layout d)
    (W : Coeff N) (χ : Line) (U : Family N) : Prop where
  tube : Tube v d D L.T W
  pre : Preliminary d L.T W U
  amp : Est d.closed expo 0 U
  error : ∀ a, Est d.closed 0 a (Corner.residual d U)
  composite : Composite v d D U χ L.χb L.b

lemma prepare (hd : Geometry d) (hv : Calibrated v) (hl : Label d D)
    (hw : Tube v d D L.T W) (hχ : Cut χ d.r₀) : ∃ U, Prepared v d D L W χ U := by
  obtain ⟨H,hH,hn⟩ := L.exists_out hd
  obtain ⟨f,hf⟩ := borel hd (L.full_control hd hw hH)
    (fun l _ hh => L.normal_approx hd W H hn l hh)
  have hu := L.preliminary hd hw hH hf
  have hr : Est (Far d L.b) expo 3 (f - fixed d.m) := by
    rw [← sub_add_sub_cancel _ (L.approx W H 1)]
    exact (((hf.rem 1).restrict (K := Far d L.b) (fun _ hx => hx.1.1)).lower (by norm_num)).add
      (L.far_control hd hw hH 1)
  have hg : Est (rim d L.b) expo 3 (f - (fixed d.m + L.leadingHead)) := by
    rw [← sub_add_sub_cancel _ (L.approx W H 1)]
    exact (((hf.rem 1).restrict (K := rim d L.b) (fun _ hx => hx.1)).lower (by norm_num)).add
      (L.wall_control hd hH W 1)
  exact ⟨f,hw,hu,hf.bounded,fun a n => FiniteMean.remove_loss (hf.error _ n) le_rfl,
    hχ,L.cut,L.bdry hd,hu.inner_trace hd hv hl hw hχ,L.at_wall hd hg,away_error hd hr⟩

lemma Prepared.reference (hp : Prepared v d D L W χ U) (hd : Geometry d)
    (hl : Label d D) : Reference v d D U :=
  ⟨hp.pre.smooth,hp.pre.flat,hp.pre.weights hd hp.tube,
    ⟨central L.T W,hp.pre.expansion hd hl hp.tube⟩,χ,L.χb,L.b,hp.composite⟩

lemma common (hd : Geometry d) (hv : Calibrated v) :
    ∃ L : Layout d, ∃ A B χ, ∃ (u : Set (E N) → Family N),
      ∀ D, Label d D → Prepared v d D L (profile L.T A B D) χ (u D) := by
  obtain ⟨P⟩ := layout_exists hd
  obtain ⟨c,hc⟩ := cut_exists hd.tube.1
  obtain ⟨A,B,hAB⟩ := two_profiles hd hv P.T
  have he (D) : ∃ U, Label d D → Prepared v d D P (profile P.T A B D) c U := by
    by_cases h : Label d D
    · obtain ⟨U,hu⟩ := prepare (L := P) hd hv h (hAB D h) hc
      exact ⟨U,fun _ => hu⟩
    exact ⟨0,fun hl => False.elim (h hl)⟩
  choose u hu using he
  exact ⟨P,A,B,c,u,hu⟩

end Corner.PulseBase
