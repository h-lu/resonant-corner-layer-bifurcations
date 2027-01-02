module
public import Resonant.FibreAtlas.Outer
public import Resonant.LiftError.Core

@[expose] public noncomputable section

-- Fibre-weighted version of Resonant.LiftError.Core
namespace Corner.LiftError
open Set Filter Topology MeasureTheory JetPull OrthogonalTube
open scoped Classical ContDiff InnerProductSpace ComplexConjugate NNReal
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
open ChartMeasure
variable {W₁ : Slot → ℝ} {u : Packet l} {ξ : E n} {e : Fin n → Packet l}
  {ψ : Field N} {Λ : Fin n → Field N} {m : ℤ} {φ₀ : ℝ}
open PacketLift Meridian
variable {v w : Packet l} {J : Finset ℤ} {a₁ a₂ : Wave} {m' : ℤ}
open PacketBounds ModelTail
variable {U₁ U₂ : ι → Packet l} {C : ℝ}
variable {g₁ g₂ : ι → Field N}
open PacketMass
variable {a₀ : ι → ℝ} {Y₀ : ι → Wave} {q₀ : ι → Slot} {d₀ : ι × ℤ → Slot → ℂ}
open LiftJets
variable {y₁ : ι → E N}

lemma axial_local_eq (H : AxialReady ν δ Γ U P₀ 𝓜 β ε h) (hs : S.L.potential = ν.lower)
    (hf : Raised δ Γ P₀ 𝓜 ε h u u₁) (hg : Raised δ Γ P₀ 𝓜 ε h v u₂)
    (hr : PacketGap.Residual ν 𝓜 h b u v) (j : Fin l)
    (hp : |(compress (𝓜 j) h p).1| < Rlog h / 2) :
    error δ U β h b u₁ u₂ (tube δ (P₀ j) p) =
      -(miss δ U (𝓜 j) (tube δ (P₀ j)) h (compress (𝓜 j) h p) *
        β (tube δ (P₀ j) p) ^ 2 * u₁ (tube δ (P₀ j) p)) := by
  have ht := axial_computed H hs hf hg hr j hp
  unfold correct place at ht
  rw [expand_compact (H.fits j).valid] at ht
  unfold error
  dsimp only at ht
  linarith

theorem axial_inner_error (hmild : FibreAtlas.Mild δ U) (H : PacketLift.AxialRange ν δ Γ U P₀ 𝓜 β ε) (hs : S.L.potential = ν.lower)
    (hu : Tame R₀ 𝓜 U₁)
    (hf : ∀ᶠ i in R₀.l, Raised δ Γ P₀ 𝓜 ε (R₀.h i) (U₁ i) (g₁ i))
    (hg : ∀ᶠ i in R₀.l, Raised δ Γ P₀ 𝓜 ε (R₀.h i) (U₂ i) (g₂ i))
    (hr : ∀ᶠ i in R₀.l, PacketGap.Residual ν 𝓜 (R₀.h i) (a₀ i) (U₁ i) (U₂ i))
    (hw : Panel R₀ w₀ ε) (j : Fin l)
    (hi : Inner R₀ (scaled R₀ (𝓜 j) w₀)) :
    Path R₀ (fun i => tube δ (P₀ j) (w₀ i)) true 0
      (fun i => error δ U β (R₀.h i) (a₀ i) (g₁ i) (g₂ i)) := by
  have hx := closed (H.widths j) hw
  have hp := LiftJets.axial_physical H hu hf hw j (b₀ := false) (by simp) (0+2)
  have hact := axial_action hmild H.toAxialAssembly hx (hf.mono fun _ h => h.smooth) hp
  have hb := JetPull.compact H.geometry.compact H.weight.1 hx 0
  have hm := H.error j (w₀ := scaled R₀ (𝓜 j) w₀) (R₀ := R₀) (hi.mono fun _ h => (central h).band)
  refine ⟨?_,?_⟩
  · filter_upwards [hact.reg,hf,hg] with i ha hi ht
    exact (ha.sub (contDiffAt_const.mul hi.smooth.contDiffAt)).sub ht.smooth.contDiffAt
  intro K
  have hcost := ((hm.mul (hb.pow 2).val).mul hp.val) K
  filter_upwards [R₀.down.eventually H.ready,hf,hg,hr,hi,hcost] with i h₀ h₁ h₂ h₃ h₄ h₅
  rw [axial_local_eq h₀ hs h₁ h₂ h₃ j h₄, norm_neg]
  exact h₅

end Corner.LiftError
