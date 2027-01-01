module
public import Resonant.ExtractWave.Estimate
public import Resonant.PacketTests.Products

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
open JetEnergy Physical ReverseTransfer
variable {Y₁ G₁ : ι → Field N} {ℓ' : ι → ℝ}
  {l₁ : ι → Fin n → ℝ} {f₁ : ι → Fin n → Field N} {I : Set ℝ}

lemma sampled (hf : Localized R₀ β₀ U Γ a ℓ Y₀ G₀)
    (hy : ∀ᶠ i in R₀.l, ClassicalField B.d (Y₀ i)) :
    Approx R₀ (fun i => Locality.sample B (G₀ i)) (fun i => Locality.sample B (Y₀ i)) := by
  have hs : ∀ᶠ i in R₀.l, Reduce.Realizes B (G₀ i) (Locality.sample B (G₀ i)) :=
    hf.regular.mono fun i hi => read_sample B hi.1.continuous.continuousOn
  apply Approx.symm
  refine ⟨(hf.space 0).cost hs,?_⟩
  apply Cost.congr ((Cost.zero R₀ true).sub (cost_of_flat (p := fun i =>
    Locality.sample B (G₀ i) - Locality.sample B (Y₀ i)) (Y := fun i => G₀ i - Y₀ i) ?_ hf.values))
  · exact Eventually.of_forall fun i => by simp only [zero_sub,neg_sub]
  filter_upwards [hs,hy] with i hi hi' x
  rw [Pi.sub_apply,ContinuousMap.sub_apply,← hi x,← read_sample B (Nonlinear.classical_cont hi') x]

lemma pair (ha : ∀ᶠ h in 𝓝[>] (0:ℝ), Window ν B.d Γ U P₀ 𝓜 β₀.field ε a h)
    (hf : Localized R₀ β₀ U Γ a ℓ Y₀ G₀) (hg : Localized R₀ β₀ U Γ a ℓ' Y₁ G₁)
    (hy : ∀ᶠ i in R₀.l, ClassicalField B.d (Y₀ i))
    (hz : ∀ᶠ i in R₀.l, ClassicalField B.d (Y₁ i)) :
    Approx R₀ (fun i => ChartMeasure.mass (profile B.d P₀ 𝓜 (R₀.h i) (G₀ i))
      (profile B.d P₀ 𝓜 (R₀.h i) (G₁ i)))
      (fun i => weighted B.d β₀.field (density N) (R₀.h i) (Y₀ i) (Y₁ i)) := by
  obtain ⟨h,H⟩ := ha.exists
  have hh := Approx.refl (PacketTests.factor H.toAssembly R₀)
  apply (hh.mul (PacketTests.mass β₀ (sampled hf hy) (sampled hg hz))).congr
  · filter_upwards [R₀.down.eventually ha,regular hf,regular hg] with i hi hi' hi''
    rw [← Transform.pairing hi.toAssembly hi.lt hi.hp hi.fits (hi.transform hi') (hi.transform hi'')]
    exact weighted_real β₀ _ _ (read_sample B hi'.1.continuous.continuousOn)
      (read_sample B hi''.1.continuous.continuousOn)
  filter_upwards [hy,hz] with i hi hi'
  exact weighted_real β₀ _ _ (read_sample B (Nonlinear.classical_cont hi)) (read_sample B (Nonlinear.classical_cont hi'))

lemma gram {l₂ : Fin n → ℝ} (hm : Modes β₀ U h I l₂ Λ) (i j : Fin n) :
    weighted B.d β₀.field (density N) h (Λ i) (Λ j) = if i = j then 1 else 0 := by
  by_cases he : i = j
  · subst j
    simp only [↓reduceIte]
    exact (hm.1 i).2.2.1
  · simp only [he,↓reduceIte]
    exact hm.2 i j he

end Corner.ExtractWave
