module
public import Resonant.PacketMass.Sum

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


open ModelTail

def trimmed (𝓜 : Fin l → Cylinder) (h : ℝ) (u : Packet l) : Packet l :=
  fun j m => trim (𝓜 j) h 2 (u j m)

lemma off (he : u j m = 0) : trimmed 𝓜 h u j m = 0 := by
  rw [trimmed,trim,he,mul_zero]

lemma real (hd : ∀ j, Strip.Valid (𝓜 j) h) (hu : RealPacket 𝓜 u) :
    RealPacket 𝓜 (trimmed 𝓜 h u) := by
  intro j
  refine ⟨(hu j).1.subset (fun _ hh he => hh (off he)),fun m => ⟨?_,?_,?_⟩⟩
  · exact mul_rapid (gate_slab (hd j) (c := 2) (by norm_num)).rapid (Packets.rapid hu j m)
  · funext z x
    change ((gate (𝓜 j) h 2 (z,x):ℂ) * u j (-m) z x) =
      star ((gate (𝓜 j) h 2 (z,x):ℂ) * u j m z x)
    rw [Packets.mirror hu,star_mul,mul_comm,Complex.star_def,Complex.conj_ofReal]
    rfl
  · exact fun hp hm => off (Packets.on_plane hu hp hm)

lemma trim_eq (u : Packet l) (𝓜 : Fin l → Cylinder) (h : ℝ) :
    cut 𝓜 h u = values (trimmed 𝓜 h u) := by
  funext j p
  rw [cut,values,values,evaluatePacket,evaluatePacket]
  have he : (fun m : ℤ => phase (m*p.2.2) * trimmed 𝓜 h u j m p.1 p.2.1) =
      fun m : ℤ => (PacketLift.mask (𝓜 j) h p:ℂ) *
        (phase (m*p.2.2) * u j m p.1 p.2.1) := by
    funext m
    exact mul_left_comm _ _ _
  rw [he,tsum_mul_left,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

lemma squared (hu : RealPacket 𝓜 u) (h : ℝ) :
    ChartMeasure.square 𝓜 h (cut 𝓜 h u) =
      values (trimmed 𝓜 h (trimmed 𝓜 h (packetSquare 𝓜 h u))) := by
  rw [← trim_eq]
  funext j p
  rw [ChartMeasure.square,cut,cut,← congrFun (congrFun (trim_eq (packetSquare 𝓜 h u) 𝓜 h) j) p,
    cut,values,values,Packets.evaluate_square hu]
  ring

lemma mass_cut (hd : ∀ j, Strip.Valid (𝓜 j) h) (hu : RealPacket 𝓜 u) (hv : RealPacket 𝓜 v) :
    mass (cut 𝓜 h u) (cut 𝓜 h v) =
      packetPair (trimmed 𝓜 h u) (trimmed 𝓜 h v) := by
  rw [trim_eq,trim_eq,packet (real hd hu) (real hd hv)]

lemma cubic_cut (hd : ∀ j, Strip.Valid (𝓜 j) h) (hu : RealPacket 𝓜 u) (hv : RealPacket 𝓜 v) :
    mass (ChartMeasure.square 𝓜 h (cut 𝓜 h u)) (cut 𝓜 h v) =
      packetPair (trimmed 𝓜 h (trimmed 𝓜 h (packetSquare 𝓜 h u))) (trimmed 𝓜 h v) := by
  rw [squared hu,trim_eq,packet (real hd (real hd (Packets.square_real hd hu))) (real hd hv)]


end Corner.PacketMass
