module
public import Resonant.Packets.Kernel

@[expose] public noncomputable section
namespace Corner.Packets
open Set Filter Topology MeasureTheory
open scoped ContDiff Classical ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 350000
variable {f g f₀ g₀ : Wave} {U V W : WaveJet} {D : Cylinder} {v : Normal}
  {a b c h z x t ε : ℝ} {s : ℂ} {r k n : ℕ} {p q : ℝ × ℝ}

open Meridian
variable {M : Fin r → Cylinder} {u w u₀ u₁ : Packet r} {i j : Fin r} {l m d : ℤ}
  {Y Y₀ Y₁ W₀ : FormPacket r} {S : Scale} {α β : ℂ} {e : Fin k → Packet r}
variable {ξ η ζ : Coeff S r}
variable {y y₁ : H} {u₂ v₂ w₂ : graph S.A}
variable {A : Set ℝ} {x₀ x₁ : E k}

def Weak (v : Normal) (M : Fin r → Cylinder) (h : ℝ) (e : Fin k → Packet r) (f : Packet r)
    (Y : FormPacket r) :=
  realDomain M Y ∧ (∀ j, fullPair (packetJet (e j)) Y = 0) ∧
    ∀ u, RealPacket M u → MPerp e u →
      fullForm v M h (packetJet u) Y = fullPair (packetJet u) (packetJet f)

variable {F : Packet r}

lemma weak_model (hu : ModelInverseSquare v M h e x₀ u) :
    Weak v M h e (packetSquare M h (packetSum e x₀)) (packetJet u) :=
  ⟨embedded hu.1,hu.2.1,hu.2.2⟩

lemma weak_full (hu : FullInverseSquare v M h e x₀ Y) :
    Weak v M h e (packetSquare M h (packetSum e x₀)) Y :=
  ⟨hu.1.1,hu.1.2,fun _ hw hp => hu.2 _ ⟨embedded hw,hp⟩⟩

namespace System

variable (P : System v M h)

lemma weak_eq (hF : MFrame v M h A e) (hf : RealPacket M F) (hY : Weak v M h e F Y) :
    P.operate (code P.S Y) = metric P.S (fields P.S (project e F)) := by
  let ξ := code P.S Y
  have he := hF.2.1
  have hZ := project_real he hf
  have hξ : Orth e ξ := (orth_full he hY.1 P.S).mpr hY.2.1
  have hz := project_orth hF hf P.S
  apply sub_eq_zero.mp
  refine detect ((P.real_operate (real_code P.S hY.1)).sub (conj_field P.S hZ).metric) ?_
  intro w hw
  rw [(sparse_fields P.S hw).dot_sub]
  have hW := project_real he hw
  have ho := project_perp hF hw P.S
  have hx := project_orth hF hw P.S
  rw [← project_pair he hw (P.frame_op hF hξ),← project_pair he hw hz,
    project_metric he hf hx]
  unfold fields
  rw [← P.full_form (embedded hW) hY.1,← full_pair P.S (embedded hW) (embedded hf),
    hY.2.2 _ hW ho,sub_self]

include P in
lemma weak_unique (hF : MFrame v M h A e) (hc : CoversNull v M h A) (hf : RealPacket M F)
    (hY : Weak v M h e F Y) (hW : Weak v M h e F W₀) : SamePacket Y W₀ := by
  rw [same_packet hY.1 hW.1 P.S]
  exact P.unique hF hc (real_code _ hY.1) (real_code _ hW.1)
    ((orth_full hF.2.1 hY.1 P.S).mpr hY.2.1) ((orth_full hF.2.1 hW.1 P.S).mpr hW.2.1)
    ((P.weak_eq hF hf hY).trans (P.weak_eq hF hf hW).symm)

lemma solved (hF : MFrame v M h A e) (hf : RealPacket M F) (hu : RealPacket M u)
    (he : P.operate (fields P.S u) = metric P.S (fields P.S (project e F)))
    (hW : realDomain M W₀) (ho : ∀ j, fullPair (packetJet (e j)) W₀ = 0) :
    fullForm v M h W₀ (packetJet (project e u)) = fullPair W₀ (packetJet F) := by
  have hξ := (orth_full hF.2.1 hW P.S).mpr ho
  apply mul_left_cancel₀ positive.ne'
  rw [P.full_form hW (embedded (project_real hF.2.1 hu)),full_pair P.S hW (embedded hf)]
  exact (P.project_op hF hu hξ).trans (by rw [he]; exact project_metric hF.2.1 hf hξ)

end System



namespace System

variable (P : System v M h)

include P in
theorem inverse (hF : MFrame v M h A e) (hc : CoversNull v M h A) (x : E k) :
    ∃ u, ModelInverseSquare v M h e x u ∧ FullInverseSquare v M h e x (packetJet u) ∧
      (∀ w, ModelInverseSquare v M h e x w → w = u) ∧
      ∀ W, FullInverseSquare v M h e x W → SamePacket W (packetJet u) := by
  have hf := square_real P.valid (combination hF.2.1 x)
  obtain ⟨w,hw,he⟩ := P.solve_projected hF hc (project_real hF.2.1 hf) (project_perp hF hf P.S)
  have hu := project_real hF.2.1 hw
  have ho := project_perp hF hw P.S
  have hs : FullInverseSquare v M h e x (packetJet (project e w)) :=
    ⟨⟨embedded hu,ho⟩,fun _ hW => P.solved hF hf hw he hW.1 hW.2⟩
  have hm : ModelInverseSquare v M h e x (project e w) :=
    ⟨hu,ho,fun _ hY hr => hs.2 _ ⟨embedded hY,hr⟩⟩
  refine ⟨_,hm,hs,fun u h => ?_,fun Y h => P.weak_unique hF hc hf (weak_full h) (weak_full hs)⟩
  exact field_injective h.1 hu P.S ((same_packet (embedded h.1) (embedded hu) P.S).mp
    (P.weak_unique hF hc hf (weak_model h) (weak_model hm)))

include P in
theorem core : PacketCore v M h :=
  ⟨fun _ => operations P.valid,fun _ hY _ => density P.S hY,
    fun _ _ => System.series (P := P),fun _ _ => System.mode_full (P := P),
    System.full_modes (P := P),fun _ _ _ hF hc => P.inverse hF hc⟩

end System

theorem all (hv : Calibrated v) (hs : ∀ i, ModelSmooth (M i)) :
    MeridianCore ∧ ∀ᶠ h in 𝓝[>] (0:ℝ),
      (∀ i, CylinderSpectrum v (M i) h) ∧ PacketCore v M h := by
  obtain ⟨S,hS⟩ := scale hv.1
  refine ⟨Meridian.core,?_⟩
  filter_upwards [Orbit.valid_all hs] with h hd
  let P : System v M h := ⟨S,hS,hd⟩
  exact ⟨fun i => (P.bound i).spectrum P.matchProfile (Orbit.regular _),P.core⟩


end Corner.Packets
