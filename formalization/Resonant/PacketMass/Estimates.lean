module
public import Resonant.PacketMass.Degrees
public import Resonant.PacketBounds.Square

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


def trimFamily (R : Regime ι) (𝓜 : Fin l → Cylinder) (U : ι → Packet l) :=
  fun i => trimmed 𝓜 (R.h i) (U i)

lemma trim_error (H : PacketBounds.Control ν 𝓜 S) (hu : Tame R₀ 𝓜 U₁) (hv : Tame R₀ 𝓜 U₂) :
    Cost R₀ true (fun i => packetPair (trimFamily R₀ 𝓜 U₁ i) (U₂ i) -
      packetPair (U₁ i) (U₂ i)) := by
  have ht := tame_trim H.models hu
  have hf := pair_flat (hu.sub ht) hv (fun j =>
    ((hu.localize j).removed (H.models j) (c := 2) (by norm_num)).2)
  apply Cost.of_le hf
  filter_upwards [hu.real,hv.real,ht.real] with i hi hj hk
  rw [PacketFrame.pair_sub S hi hk hj,norm_sub_rev]
  exact le_rfl

lemma both (H : PacketBounds.Control ν 𝓜 S) (hu : Tame R₀ 𝓜 U₁) (hv : Tame R₀ 𝓜 U₂) :
    Cost R₀ true (fun i => packetPair (trimFamily R₀ 𝓜 U₁ i) (trimFamily R₀ 𝓜 U₂ i) -
      packetPair (U₁ i) (U₂ i)) := by
  have ht := tame_trim H.models hv
  apply ((trim_error H hu ht).add (trim_error H hv hu)).congr
  filter_upwards [hu.real,hv.real,ht.real] with i hi hj hk
  unfold trimFamily
  rw [Packets.pair_symm hk hi S,Packets.pair_symm hj hi S]
  ring

lemma mass_error (H : PacketBounds.Control ν 𝓜 S) (hu : Tame R₀ 𝓜 U₁) (hv : Tame R₀ 𝓜 U₂) :
    Cost R₀ true (fun i => mass (cut 𝓜 (R₀.h i) (U₁ i)) (cut 𝓜 (R₀.h i) (U₂ i)) -
      packetPair (U₁ i) (U₂ i)) := by
  apply (both H hu hv).congr
  filter_upwards [hu.real,hv.real,H.systems R₀] with i hi hj ⟨P⟩
  rw [mass_cut P.valid hi hj]
  rfl

theorem cubic_error (H : PacketBounds.Control ν 𝓜 S) (hu : Tame R₀ 𝓜 U₁) (hv : Tame R₀ 𝓜 U₂) :
    Cost R₀ true (fun i => mass (ChartMeasure.square 𝓜 (R₀.h i) (cut 𝓜 (R₀.h i) (U₁ i)))
      (cut 𝓜 (R₀.h i) (U₂ i)) - packetPair (packetSquare 𝓜 (R₀.h i) (U₁ i)) (U₂ i)) := by
  have hf := H.square hu
  apply ((both H (tame_trim H.models hf) hv).add (trim_error H hf hv)).congr
  filter_upwards [hu.real,hv.real,H.systems R₀] with i hi hj ⟨P⟩
  rw [cubic_cut P.valid hi hj]
  unfold trimFamily
  ring


end Corner.PacketMass
