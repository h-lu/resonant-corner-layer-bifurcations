module
public import Resonant.PacketMass.Estimates

@[expose] public noncomputable section
namespace Corner.PacketMass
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


theorem weighted_error (H : PacketBounds.Control ν 𝓜 S)
    (A : PacketLift.Range ν δ Γ U P₀ 𝓜 β ε)
    (hu : Tame R₀ 𝓜 U₁) (hv : Tame R₀ 𝓜 U₂)
    (hf : ∀ᶠ i in R₀.l, CutoffLift δ Γ P₀ 𝓜 (R₀.h i) (U₁ i) (g₁ i))
    (hg : ∀ᶠ i in R₀.l, CutoffLift δ Γ P₀ 𝓜 (R₀.h i) (U₂ i) (g₂ i)) :
    Cost R₀ true (fun i => weighted δ β (density N) (R₀.h i) (g₁ i) (g₂ i) -
      packetPair (U₁ i) (U₂ i)) := by
  apply (mass_error H hu hv).congr
  filter_upwards [hu.real,hv.real,hf,hg,R₀.down.eventually A.ready] with i hi hj hk hl ha
  rw [Transform.pairing A.toAssembly A.lt ha.hp ha.fits
    (cutoff_transform ha hi hk) (cutoff_transform ha hj hl)]

theorem source_error (H : PacketBounds.Control ν 𝓜 S)
    (A : PacketLift.Range ν δ Γ U P₀ 𝓜 β ε)
    (hu : Tame R₀ 𝓜 U₁) (hv : Tame R₀ 𝓜 U₂)
    (hf : ∀ᶠ i in R₀.l, CutoffLift δ Γ P₀ 𝓜 (R₀.h i) (U₁ i) (g₁ i))
    (hg : ∀ᶠ i in R₀.l, CutoffLift δ Γ P₀ 𝓜 (R₀.h i) (U₂ i) (g₂ i)) :
    Cost R₀ true (fun i => density N (R₀.h i) * (∫ x in δ.Ω, (g₁ i x)^2 * g₂ i x) -
      packetPair (packetSquare 𝓜 (R₀.h i) (U₁ i)) (U₂ i)) := by
  apply (cubic_error H hu hv).congr
  filter_upwards [hu.real,hv.real,hf,hg,R₀.down.eventually A.ready] with i hi hj hk hl ha
  rw [Transform.cubic A.toAssembly A.lt ha.hp ha.fits
    (cutoff_transform ha hi hk) (cutoff_transform ha hj hl)]


end Corner.PacketMass
