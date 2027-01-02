module
public import Resonant.ChartMeasure.Rectangle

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


lemma two_mem (hp : pair s₂ ∈ rect ε) : two s₂ ∈ block ε := ⟨hp.1,hp.2,arc_zero⟩

lemma three_mem (hp : triple s₃ ∈ block ε) : three s₃ ∈ block ε :=
  triple_eq s₃ ▸ hp

lemma arcs : MeasurableSet arc := measurableSet_Ico
lemma block_meas (ε : ℝ) : MeasurableSet (block ε) := measurableSet_Ioo.prod (arcs.prod arcs)

lemma plane_image (H : Layout δ₂ Y₂ M) (ht : M.toroidal = false) (ε) :
    (tube δ₂ Y₂ ∘ two) '' (pair ⁻¹' rect ε) = Locality.band δ₂ (image Y₂) ε := by
  refine Subset.antisymm (image_subset_iff.mpr fun s hs => in_band (two_mem hs)) ?_
  intro y hy
  obtain ⟨⟨r,x,φ⟩,hp,rfl⟩ := represent H _ hy
  refine ⟨!₂[r,x],?_,?_⟩
  · change (r,x) ∈ rect ε
    exact ⟨hp.1,hp.2.1⟩
  change δ₂.atR (Y₂ x 0) r = δ₂.atR (Y₂ x φ) r
  rw [H.dummy ht x φ]

lemma space_image (H : Layout δ₃ Y₃ M) (ε) :
    (tube δ₃ Y₃ ∘ three) '' (triple ⁻¹' block ε) = Locality.band δ₃ (image Y₃) ε := by
  refine Subset.antisymm (image_subset_iff.mpr fun s hs => in_band (three_mem hs)) ?_
  intro y hy
  obtain ⟨p,hp,rfl⟩ := represent H _ hy
  exact ⟨triple.symm p,by simp [hp],by simp [← triple_eq]⟩

lemma plane_inj (H : Width δ₂ Y₂ M β₂ ε) :
    InjOn (tube δ₂ Y₂ ∘ two) (pair ⁻¹' rect ε) := by
  intro x hx y hy he
  obtain ⟨h₁,h₂,_⟩ := identify H (two_mem hx) (two_mem hy) he
  exact pair.injective (Prod.ext h₁ h₂)

lemma space_inj (H : Width δ₃ Y₃ M β₃ ε) (ht : M.toroidal = true) :
    InjOn (tube δ₃ Y₃ ∘ three) (triple ⁻¹' block ε) := by
  intro x hx y hy he
  obtain ⟨h₁,h₂,h₃⟩ := identify H (three_mem hx) (three_mem hy) he
  exact triple.injective (by rw [triple_eq,triple_eq]; exact Prod.ext h₁ (Prod.ext h₂ (h₃ ht)))

def pull (δ : Data N) (Y : ℝ → ℝ → E N) (M : Cylinder) (G : Field N) (p : Slot) :=
  CylinderOp.jac M p.1 p.2.1 * G (tube δ Y p)

lemma plane_change (H : Width δ₂ Y₂ M β₂ ε) (ht : M.toroidal = false) (G : Field 2) :
    (∫ x in Locality.band δ₂ (image Y₂) ε, G x) =
      ∫ p in rect ε, pull δ₂ Y₂ M G (p.1,p.2,0) := by
  have hm := pair.measurable (show MeasurableSet (rect ε) from measurableSet_Ioo.prod arcs)
  have hd := (H.smooth.comp two.contDiff).differentiable (by simp)
  rw [← plane_image H.toLayout ht,integral_image_eq_integral_abs_det_fderiv_smul volume hm
    (fun x _ => (hd x).hasFDerivAt.hasFDerivWithinAt) (plane_inj H)]
  rw [← pair_pres.setIntegral_preimage_emb pair.measurableEmbedding]
  apply setIntegral_congr_fun hm
  intro x hx
  dsimp only
  rw [smul_eq_mul,ContinuousLinearMap.det,plane_det (H.smooth.differentiable (by simp) _)
    (H.reg (abs_lt.mpr (two_mem hx).1).le) ht]
  rfl

lemma space_change (H : Width δ₃ Y₃ M β₃ ε) (ht : M.toroidal = true) (G : Field 3) :
    (∫ x in Locality.band δ₃ (image Y₃) ε, G x) =
      ∫ p in block ε, pull δ₃ Y₃ M G p := by
  have hm := triple.measurable (block_meas ε)
  have hd := (H.smooth.comp three.contDiff).differentiable (by simp)
  rw [← space_image H.toLayout,integral_image_eq_integral_abs_det_fderiv_smul volume hm
    (fun x _ => (hd x).hasFDerivAt.hasFDerivWithinAt) (space_inj H ht)]
  rw [← triple_pres.setIntegral_preimage_emb triple.measurableEmbedding]
  apply setIntegral_congr_fun hm
  intro x hx
  dsimp only
  rw [triple_eq,smul_eq_mul,ContinuousLinearMap.det,space_det (H.smooth.differentiable (by simp) _)
    (H.reg (abs_lt.mpr (three_mem hx).1).le) ht]
  rfl


end Corner.ChartMeasure
