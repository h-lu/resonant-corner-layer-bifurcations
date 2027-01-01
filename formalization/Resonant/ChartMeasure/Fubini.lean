module
public import Resonant.ChartMeasure.Charts

@[expose] public noncomputable section
namespace Corner.ChartMeasure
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
open ChartDomain
variable {δ₂ : Data 2} {δ₃ : Data 3} {Y₂ : ℝ → ℝ → E 2} {Y₃ : ℝ → ℝ → E 3}
  {β₂ : Field 2} {β₃ : Field 3} {L₂ : Slot → E 2} {L₃ : Slot → E 3}
  {s₂ : E 2} {s₃ : E 3} {G : Field N}


def raw (ε : ℝ) (F : Slot → ℝ) :=
  ∫ x in arc, ∫ φ in arc, ∫ t in Ioo (-ε) ε, F (t,x,φ)

lemma uncurl {A B : Type} [MeasureSpace A] [MeasureSpace B]
    [SigmaFinite (volume : Measure A)] [SigmaFinite (volume : Measure B)]
    {s : Set A} {t : Set B} {F : A × B → ℝ} (hf : IntegrableOn F (s ×ˢ t)) :
    (∫ p in s ×ˢ t, F p) = ∫ y in t, ∫ x in s, F (x,y) := by
  have hu : Integrable F ((volume.restrict s).prod (volume.restrict t)) := by
    rw [Measure.prod_restrict]
    exact hf
  refine (setIntegral_prod _ hf).trans ?_
  exact integral_integral_swap (f := fun x y => F (x,y)) hu

lemma block_raw {F : Slot → ℝ} (hf : IntegrableOn F (block ε)) :
    (∫ p in block ε, F p) = raw ε F := by
  have hu : Integrable F
      ((volume.restrict (Ioo (-ε) ε)).prod (volume.restrict (arc ×ˢ arc))) := by
    rw [Measure.prod_restrict]
    exact hf
  refine (uncurl hf).trans ?_
  exact setIntegral_prod _ (s := arc) (t := arc) hu.integral_prod_right

lemma pull_cont (H : Width δ Y M β ε) (hg : ContinuousOn G δ.closed) :
    ContinuousOn (pull δ Y M G) (box ε) := by
  intro p hp
  have he := abs_le.mpr hp.1
  have hc := H.interior (p := p) he
  have hj := CylinderOp.jac_regular H.frame (p := CylinderOp.pairOf p) (H.bounds _ he _).2
  have hd : ContinuousAt CylinderOp.pairOf p := continuousAt_fst.prodMk continuousAt_snd.fst
  exact (hj.continuousAt.comp hd).continuousWithinAt.mul
    ((hg _ (subset_closure hc)).comp (H.smooth.continuous.continuousWithinAt)
      (fun q hq => subset_closure (H.interior (abs_le.mpr hq.1))))

lemma integrable_block (H : Width δ Y M β ε) (hg : ContinuousOn G δ.closed) :
    IntegrableOn (pull δ Y M G) (block ε) :=
  ((pull_cont H hg).integrableOn_compact (compact_box ε)).mono_set <|
    fun _ h => ⟨Ioo_subset_Icc_self h.1,Ico_subset_Icc_self h.2.1,Ico_subset_Icc_self h.2.2⟩

lemma integrable_rect (H : Width δ Y M β ε) (hg : ContinuousOn G δ.closed) :
    IntegrableOn (fun p : ℝ × ℝ => pull δ Y M G (p.1,p.2,0)) (rect ε) := by
  have hc : ContinuousOn (fun p : ℝ × ℝ => pull δ Y M G (p.1,p.2,0))
      (Icc (-ε) ε ×ˢ Icc 0 period) :=
    (pull_cont H hg).comp (continuous_fst.prodMk
      (continuous_snd.prodMk continuous_const)).continuousOn
      (fun _ h => ⟨h.1,h.2,Ico_subset_Icc_self arc_zero⟩)
  exact (hc.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (fun _ h => ⟨Ioo_subset_Icc_self h.1,Ico_subset_Icc_self h.2⟩)

lemma arc_size : volume.real arc = period := by
  rw [arc,Real.volume_real_Ico,sub_zero,max_eq_left Meridian.positive.le]


end Corner.ChartMeasure
