module
public import Resonant.HarmonicBlock.Mass

@[expose] public noncomputable section
namespace Corner.CenterRank
open Set Filter Topology MeasureTheory Meridian Packets
open scoped Classical ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 420000
variable {r k n N : ℕ} {v : Normal} {M : Fin r → Cylinder} {h a b t l s : ℝ}
  {A : Set ℝ} {e : Fin k → Packet r} {u w y z : Packet r} {x : E k}
  {S : Scale} {P : Packets.System v M h}

open Module PacketFrame
variable {i : Fin r} {m : ℕ} {d : ℤ} {j : Fin r} {f g : Wave} {α : ℂ}
variable {ξ ζ u₀ w₀ : Wave} {β : ℂ}
variable {D : Cylinder} {p q : ℕ}
variable {L : Levels} {ψ : Traveling} {c : ℝ}
open HarmonicBlock
variable {V W : Packet 1} {T : Fin k → Packet 1}

abbrev single (D : Cylinder) := fun _ : Fin 1 => D

structure Selected (v : Normal) (D : Cylinder) (L : Levels) (ψ : Traveling)
    (h : ℝ) (n m : ℕ) (A : Set ℝ) : Prop extends MeanWindow.Pair v D L ψ h n m where
  small : h < 1
  narrow : ∀ b ∈ A, |b| ≤ h^8
  included : ∀ σ, L h n m σ ∈ A

namespace Selected
variable (R : Selected v D L ψ h n m A)
include R

lemma system : Nonempty (Packets.System v (single D) h) := by
  obtain ⟨S,hs⟩ := Meridian.scale R.cc.calibrated.lower
  exact ⟨S,hs,fun _ => R.cc.valid⟩

lemma support (ha : a ∈ A) (hV : MMode v (single D) h a V) (hd : V 0 d ≠ 0) :
    d.natAbs = m ∧ ∃ σ, a = L h n m σ := by
  obtain ⟨P⟩ := R.system
  obtain ⟨f,hf,_⟩ := PacketSpace.component P hV hd
  exact R.exclude R.small (PacketSpace.index hV.1 hd) hf (R.narrow _ ha)

lemma captured (ha : a ∈ A) (hV : MMode v (single D) h a V) :
    ∃ σ, a = L h n m σ := by
  obtain ⟨P⟩ := R.system
  obtain ⟨j,d,hd,_⟩ := PacketSpace.hit P hV
  rw [Subsingleton.elim j 0] at hd
  exact (R.support ha hV hd).2

lemma spans (ha : a ∈ A) (hV : MMode v (single D) h a V) :
    Quartic.Spans (ψ h n m) (star (ψ h n m)) (V 0 m) := by
  by_cases hn : V 0 m = 0
  · exact ⟨0,0,by simp [hn]⟩
  obtain ⟨P⟩ := R.system
  obtain ⟨f,hf,α,he⟩ := PacketSpace.component P hV hn
  obtain ⟨σ,rfl⟩ := R.captured ha hV
  rw [Int.natAbs_natCast] at hf
  rw [he]
  exact scaled (Quartic.covering R.cc.frame hf) α

lemma member (hf : Quartic.Spans (ψ h n m) (star (ψ h n m)) f) :
    pair (0 : Fin 1) m f ∈ PacketSpace.band v (single D) h A := by
  obtain ⟨P⟩ := R.system
  exact in_band P R.cc R.active R.included hf

lemma recover (ha : a ∈ A) (hV : MMode v (single D) h a V) (hW : RealPacket (single D) W)
    (ho : ∀ d : ℤ, d.natAbs ≠ m → W 0 d = 0) (he : V 0 m = W 0 m) : V = W := by
  funext j d
  rw [Subsingleton.elim j 0]
  by_cases hd : d.natAbs = m
  · rcases (show d = m ∨ d = -(m:ℤ) by omega) with rfl|rfl
    · exact he
    rw [mirror hV.1,mirror hW,he]
  rw [ho _ hd]
  exact by_contra fun hn => hd (R.support ha hV hn).1

end Selected

end Corner.CenterRank
