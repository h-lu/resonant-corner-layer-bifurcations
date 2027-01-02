module
public import Resonant.ChartMeasure.Columns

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


def pair : E 2 ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow

def triple : E 3 ≃ᵐ Slot :=
  ((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0)).trans
      ((MeasurableEquiv.refl ℝ).prodCongr MeasurableEquiv.finTwoArrow)

lemma pair_eq (x : E 2) : pair x = (x 0,x 1) := rfl
lemma triple_eq (x : E 3) : triple x = three x := by
  change (x 0,x ((0:Fin 3).succAbove 0),x ((0:Fin 3).succAbove 1)) = _
  simp [three_apply]

lemma pair_pres : MeasurePreserving pair :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp _).trans
    (volume_preserving_finTwoArrow ℝ)

lemma triple_pres : MeasurePreserving triple := by
  exact ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp _).trans
    (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0)).trans
    (e' := ((MeasurableEquiv.refl ℝ).prodCongr MeasurableEquiv.finTwoArrow))
    ((MeasurePreserving.id (volume : Measure ℝ)).prod (volume_preserving_finTwoArrow ℝ))

def arc := Ico (0:ℝ) period
def rect (ε : ℝ) := Ioo (-ε) ε ×ˢ arc
def block (ε : ℝ) := Ioo (-ε) ε ×ˢ arc ×ˢ arc

lemma arc_zero : (0:ℝ) ∈ arc := ⟨le_rfl,Meridian.positive⟩

lemma represent (H : Layout δ Y M) (x₀ : E N) (hx : x₀ ∈ Locality.band δ (image Y) ε) :
    ∃ p ∈ block ε, tube δ Y p = x₀ := by
  obtain ⟨_,⟨⟨x,φ⟩,rfl⟩,t,ht,rfl⟩ := hx
  obtain ⟨y,hy,he⟩ := (H.periodic.1 φ).exists_mem_Ico₀ Meridian.positive x
  obtain ⟨θ,hθ,hf⟩ := (H.periodic.2 y).exists_mem_Ico₀ Meridian.positive φ
  exact ⟨(t,y,θ),⟨ht,hy,hθ⟩,congrArg (fun v => δ.atR v t) (he.trans hf).symm⟩

lemma in_band (hp : p ∈ block ε) : tube δ Y p ∈ Locality.band δ (image Y) ε :=
  ⟨_,⟨p.2,rfl⟩,p.1,hp.1,rfl⟩

lemma identify (H : Width δ Y M β ε) (hp : p ∈ block ε) (hq : q ∈ block ε)
    (he : tube δ Y p = tube δ Y q) :
    p.1 = q.1 ∧ p.2.1 = q.2.1 ∧ (M.toroidal = true → p.2.2 = q.2.2) := by
  obtain ⟨T₀⟩ := Outside.collar H.geom
  have h₁ := T₀.inverse _ (H.mem p.2.1 p.2.2) p.1
    ((abs_lt.mpr hp.1).trans (H.lt.trans T₀.radius))
  have h₂ := T₀.inverse _ (H.mem q.2.1 q.2.2) q.1
    ((abs_lt.mpr hq.1).trans (H.lt.trans T₀.radius))
  unfold tube at he
  rw [he] at h₁
  exact ⟨h₁.1.symm.trans h₂.1,H.unique _ hp.2.1 _ hq.2.1 _ hp.2.2 _ hq.2.2
    (h₁.2.symm.trans h₂.2)⟩


end Corner.ChartMeasure
