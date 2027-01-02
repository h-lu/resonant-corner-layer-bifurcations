module
public import Resonant.ExtractWave.Formula

@[expose] public noncomputable section
namespace Corner.ExtractWave
open Set Filter Topology MeasureTheory JetPull OrthogonalTube
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {N : ℕ} {δ : Data N} {M : Cylinder} {ν : Normal} {U : Family N}
  {Γ : Set (E N)} {Y : ℝ → ℝ → E N} {p q : Slot} {a b c h r s t x y z ρ φ θ : ℝ}
  {W : ℝ → E N}   {g : Placement}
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
variable {u₁ u₂ : Field N} {V₁ V₂ : Fin l → Slot → ℝ} {F₁ F₂ : Slot → ℝ}
open ChartMeasure Locality
variable {W₁ : Slot → ℝ} {u : Packet l} {ξ : E n} {e : Fin n → Packet l}
  {ψ : Field N} {Λ : Fin n → Field N} {m : ℤ} {φ₀ : ℝ}

open PacketLift
variable {f₀ : Field N}
open CylinderOp
open Cluster LogMask
variable {B : Folds.Base N} {β₀ : Weight B} {ℓ : ι → ℝ} {Y₀ G₀ : ι → Field N}
    {x₁ : ι → E N}

lemma regular (hf : Localized R₀ β₀ U Γ a ℓ Y₀ G₀) :
    ∀ᶠ i in R₀.l, Supported B.d Γ a (R₀.h i) (G₀ i) :=
  hf.regular.mono fun _ h => ⟨h.1,h.2.1⟩

lemma field_cost (hf : Localized R₀ β₀ U Γ a ℓ Y₀ G₀)
    (hx : ∀ᶠ i in R₀.l, x₁ i ∈ B.d.closed) : Cost R₀ false (fun i => G₀ i (x₁ i)) := by
  obtain ⟨A,hA,ha⟩ := hf.space 0
  apply Cost.of_le hA
  filter_upwards [ha,hx] with i hi hy
  simpa only [norm_iteratedFDeriv_zero] using hi _ hy

lemma defect_cost (hf : Localized R₀ β₀ U Γ a ℓ Y₀ G₀)
    (hx : ∀ᶠ i in R₀.l, x₁ i ∈ B.d.Ω) :
    Cost R₀ true (fun i => LogMask.defect β₀ U (R₀.h i) (ℓ i) (G₀ i) (x₁ i)) := by
  intro K
  filter_upwards [hf.error K,hx] with i hi hy
  rw [Real.norm_eq_abs]
  exact hi _ hy

theorem along (ha : ∀ᶠ h in 𝓝[>] (0:ℝ), Window ν B.d Γ U P₀ 𝓜 β₀.field ε a h)
    (hf : Localized R₀ β₀ U Γ a ℓ Y₀ G₀) (S : Meridian.Scale) (j : Fin l) (hw : Inner R₀ w₀) :
    Cost R₀ true (fun i => residual S B.d P₀ 𝓜 (R₀.h i) (ℓ i) (G₀ i) j (w₀ i)) := by
  obtain ⟨h,H⟩ := ha.exists
  let X := fun i => place (𝓜 j) (tube B.d (P₀ j)) (R₀.h i) (w₀ i)
  have hi := R₀.down.eventually ha
  have hx : ∀ᶠ i in R₀.l, X i ∈ B.d.Ω := (hi.and hw.tube).mono fun _ h =>
    (h.1.fits j).location (p := w₀ _) h.2
  have hc : ∀ᶠ i in R₀.l, X i ∈ B.d.closed := hx.mono fun _ hi => subset_closure hi
  have hb := (JetPull.compact B.ok.compact β₀.smooth hc 0).val
  have hm := (H.error j hw.tube 0).val
  have he := (defect_cost hf hx).add (hm.mul (field_cost hf hc))
  apply ((he.mul_left (hb.mul hb)).mul_left (multiplier (H.widths j) hw)).congr
  filter_upwards [hi,regular hf,hw] with i hi' hg hv
  exact formula hi' hg S (ℓ i) j (abs_le.mpr hv.1)

theorem small (ha : ∀ᶠ h in 𝓝[>] (0:ℝ), Window ν B.d Γ U P₀ 𝓜 β₀.field ε a h)
    (hf : Localized R₀ β₀ U Γ a ℓ Y₀ G₀) (S : Meridian.Scale) :
    Cost R₀ true (fun i => ChartMeasure.mass (residual S B.d P₀ 𝓜 (R₀.h i) (ℓ i) (G₀ i))
      (residual S B.d P₀ 𝓜 (R₀.h i) (ℓ i) (G₀ i))) := by
  refine ReverseWaves.mass_small (V₁ := fun i =>
    residual S B.d P₀ 𝓜 (R₀.h i) (ℓ i) (G₀ i)) ?_ (fun j _ hw => along ha hf S j hw)
  intro j
  filter_upwards [R₀.down.eventually ha,regular hf] with i hi hg
  exact ⟨((hi.response hg S (ℓ i)).residual j).smooth.continuous,hi.zero hg S (ℓ i) j⟩

end Corner.ExtractWave
