module
public import Resonant.CenterBlocks.Split

@[expose] public noncomputable section
namespace Corner.CenterBlocks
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

open CenterRank
variable {J : ℕ → ℝ} {F : E k → E k}

lemma factor_zero (hm : 0 < m) (D : Cylinder) (h : ℝ) (f : Wave) :
    packetSquare (single D) h (pair (0:Fin 1) m f) 0 0 =
      sourceK D h f + sourceK D h f := by
  rw [split,Pi.add_apply,Pi.add_apply,HarmonicBlock.base,selfK,away (m := 2*m) (by omega : (0:ℤ).natAbs ≠ 2*m),
    add_zero]

lemma factor_twice (hm : 0 < m) (D : Cylinder) (h : ℝ) (f : Wave) :
    packetSquare (single D) h (pair (0:Fin 1) m f) 0 (2*m:ℕ) = sourceW D h f := by
  rw [split,Pi.add_apply,Pi.add_apply,away (m := 0) (by omega : ((2*m:ℕ):ℤ).natAbs ≠ 0),
    zero_add,pos (by omega : 0 < 2*m)]

lemma cubic_zero (hm : 0 < m) (hd : Strip.Valid D h) (ht : D.toroidal = true)
    (hf : rapidWave f) :
    packetPair (packetSquare (single D) h (pair (0:Fin 1) m f)) (pair 0 m f) = 0 := by
  have hr := square_real (M := single D) (fun _ => hd)
    (real (i := (0:Fin 1)) (m := m) hf (Or.inl ht))
  rw [mass hr hf,split,Pi.add_apply,Pi.add_apply,
    away (m := 0) (by omega : (m:ℤ).natAbs ≠ 0),
    away (m := 2*m) (by omega : (m:ℤ).natAbs ≠ 2*m),add_zero]
  simp [bracket,cylInt]

lemma pair_three (S : Scale) (hd : Strip.Valid D h) (ht : D.toroidal = true)
    (hf : rapidWave f) (hV : RealPacket (single D) V) (m : ℕ) :
    packetPair (packetSquare (single D) h (pair (0:Fin 1) m f)) V =
      2*(bracket (V 0 0) (sourceK D h f)).re +
      2*(bracket (V 0 (2*m:ℕ)) (sourceW D h f)).re := by
  obtain ⟨hk,hw⟩ := Quartic.sources hd hf
  have h₁ : RealPacket (single D) (pair (0:Fin 1) 0 (sourceK D h f)) := real hk (Or.inr rfl)
  have h₂ : RealPacket (single D) (pair (0:Fin 1) (2*m) (sourceW D h f)) := real hw (Or.inl ht)
  rw [split,pair_add S h₁ h₂ hV,pair_symm h₁ hV S,pair_symm h₂ hV S,mass hV hk,mass hV hw,
    Nat.cast_zero]

end Corner.CenterBlocks
