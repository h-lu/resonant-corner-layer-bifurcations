module
public import Resonant.ChartDomain.Section

@[expose] public noncomputable section
namespace Corner.ChartDomain
open Set Filter Topology MeasureTheory JetPull OrthogonalTube
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {N : ℕ} {δ : Data N} {M : Cylinder} {ν : Normal} {U : Family N}
  {Γ : Set (E N)} {Y : ℝ → ℝ → E N} {p q : Slot} {a b c h r s t x y z ρ φ θ : ℝ}
  {W : ℝ → E N} {u v w : E N} {f : Revolution} {g : Placement}
variable {l : ℕ} {P₀ : Feet N l} {𝓜 : Fin l → Cylinder} {β : Field N} {j k : Fin l}
  {ι : Type} {R₀ : Away.Regime ι} {w₀ : ι → Slot} {n : ℕ} {S : Meridian.Scale}
open TubeChart
variable {ε η L c₀ : ℝ} {x₀ y₀ : E N} {X₀ : Slot → E N}


open Mixed Away
variable {Z₀ : Type} [NormedAddCommGroup Z₀] [NormedSpace ℝ Z₀]
  {F : E N → Z₀} {f : ι → E N → Z₀} {b₀ : Bool}

lemma through (hx : ContDiffAt ℝ ∞ X₀ p) (hr : OrthogonalTube.Regular M X₀ p)
    (hf : ContDiffAt ℝ ∞ (F ∘ X₀) p) : ContDiffAt ℝ ∞ F (X₀ p) := by
  obtain ⟨G,hg,hs,he⟩ := local_right hx hr
  have hh : ContDiffAt ℝ ∞ (F ∘ X₀) (G (X₀ p)) := hg.symm ▸ hf
  exact (hh.comp _ hs).congr_of_eventuallyEq (he.mono fun _ h => congrArg F h.symm)

lemma smooth_right (H : Width δ Y M β ε) (hp : |p.1| ≤ ε) :
    ContDiffAt ℝ ∞ (right M (tube δ Y)) p := by
  have h := H.reg hp
  have ha := (smooth_rate H.frame (p := p) (H.bounds _ hp _).2).pow 2
  have hb := ((smooth_radius H.frame).contDiffAt (x := p)).pow 2
  have hc (v : Slot) : ContDiffAt ℝ ∞ (fun q => innerSL ℝ (D v (tube δ Y) q)) p :=
    (innerSL ℝ (E := E N)).contDiff.contDiffAt.comp _ (D_smooth H.smooth.contDiffAt v)
  have hl := (ha.inv (pow_ne_zero _ (Ortho.gp h).ne')).smul (hc T)
  have hm := (hb.inv (pow_ne_zero _ (Ortho.bp h).ne')).smul (hc OrthogonalTube.P)
  have hu := (ContinuousLinearMap.prodL (𝕜 := ℝ) (E := E N) (F := ℝ) (G := ℝ) ℝ).contDiff (n := ∞)
  have hv := (ContinuousLinearMap.prodL (𝕜 := ℝ) (E := E N) (F := ℝ) (G := ℝ × ℝ) ℝ).contDiff (n := ∞)
  exact hv.contDiffAt.comp p ((hc R).prodMk (hu.contDiffAt.comp p (hl.prodMk hm)))

def box (ε : ℝ) := Icc (-ε) ε ×ˢ Icc (0:ℝ) period ×ˢ Icc (0:ℝ) period

lemma compact_box (ε) : IsCompact (box ε) :=
  isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)

lemma Width.descend (H : Width δ Y M β ε)
    (hw : ∀ᶠ i in R₀.l, w₀ i ∈ box ε ∧ |(w₀ i).1| < ε)
    (hf : Mixed.Path R₀ w₀ b₀ n (fun i => f i ∘ tube δ Y)) :
    Mixed.Path R₀ (fun i => tube δ Y (w₀ i)) b₀ n f := by
  induction n generalizing f with
  | zero =>
    exact ⟨(hw.and hf.reg).mono fun _ hi =>
      through H.smooth.contDiffAt (H.reg hi.1.2.le) hi.2,hf.val⟩
  | succ n ih =>
    apply (ih hf.down).build
    intro v hv
    apply ih
    have hl := JetPull.compact (compact_box ε)
      (fun p hp => smooth_right H (p := p) (abs_le.mpr hp.1)) (hw.mono fun _ h => h.1) n
    apply (hf.differential.applyLeft (hl.app (Run.fixed hv))).congr
    filter_upwards [hw,hf.reg] with i hi hg
    have hu := through H.smooth.contDiffAt (H.reg hi.2.le) hg
    filter_upwards [H.smooth.continuous.continuousAt.eventually (Mixed.nearby hu),
      (continuous_fst.abs.continuousAt.eventually (gt_mem_nhds hi.2))] with q hq hq'
    unfold step
    rw [fderiv_comp _ hq (H.smooth.differentiable (by simp) q),ContinuousLinearMap.comp_apply,
      right_inverse (H.reg (le_of_lt hq'))]
    rfl


end Corner.ChartDomain
