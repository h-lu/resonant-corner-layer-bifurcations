module
public import Resonant.ChartMeasure.Fubini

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


lemma plane_raw (H : Width δ₂ Y₂ M β₂ ε) (ht : M.toroidal = false)
    {G : Field 2} (hg : ContinuousOn G δ₂.closed) :
    raw ε (pull δ₂ Y₂ M G) = period * ∫ x in Locality.band δ₂ (image Y₂) ε, G x := by
  rw [plane_change H ht]
  have he := uncurl (integrable_rect H hg)
  rw [rect,he,← integral_const_mul,raw]
  apply setIntegral_congr_fun arcs
  intro x _
  have hf (φ t) : pull δ₂ Y₂ M G (t,x,φ) = pull δ₂ Y₂ M G (t,x,0) := by
    simp [pull,tube,H.dummy ht]
  simp only [hf,setIntegral_const,arc_size,smul_eq_mul]

lemma space_raw (H : Width δ₃ Y₃ M β₃ ε) (ht : M.toroidal = true)
    {G : Field 3} (hg : ContinuousOn G δ₃.closed) :
    raw ε (pull δ₃ Y₃ M G) = ∫ x in Locality.band δ₃ (image Y₃) ε, G x :=
  (block_raw (integrable_block H hg)).symm.trans (space_change H ht G).symm

theorem normalized (H : Width δ Y M β ε) (hh : 0 < h) (hg : ContinuousOn G δ.closed) :
    density N h * (∫ x in Locality.band δ (image Y) ε, G x) =
      raw ε (pull δ Y M G) / (period^2 * h) := by
  have ht := Ortho.dim (H.reg (p := (0,0,0)) (by simpa using H.pos.le))
  have hp := Meridian.positive
  by_cases hc : M.toroidal = true
  · rw [ite_eq_left hc] at ht
    subst N
    rw [space_raw H hc hg,density]
    ring
  · rw [ite_eq_right hc] at ht
    subst N
    rw [plane_raw H (Bool.eq_false_iff.mpr hc) hg,density]
    norm_num
    field_simp


end Corner.ChartMeasure
