module
public import Resonant.CenterBlocks.Tests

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

def planeSquare (D : Cylinder) (h : ℝ) (ξ : Wave) (α : ℂ) :=
  packetSquare (single D) h (one (0:Fin 1) ξ α)

lemma at_zero (D : Cylinder) (h : ℝ) (ξ : Wave) (α : ℂ) :
    planeSquare D h ξ α 0 0 = Quartic.forcing D h ξ α := by
  funext z x
  rw [planeSquare,packetSquare,tsum_eq_single (0:ℤ)]
  · rw [sub_zero,one_eq]
    simp only [Quartic.forcing,sourceW,sq]
  intro b hb
  have he : one (0:Fin 1) ξ α 0 b = 0 :=
    away (i := (0:Fin 1)) (j := 0) (f := α • ξ) (by omega)
  rw [he,Pi.zero_apply,Pi.zero_apply,zero_mul]

lemma outside (D : Cylinder) (h : ℝ) (ξ : Wave) (α : ℂ) (hd : d ≠ 0) :
    planeSquare D h ξ α 0 d = 0 := by
  have he (l : ℤ) (hl : l ≠ 0) : one (0:Fin 1) ξ α 0 l = 0 :=
    away (i := (0:Fin 1)) (j := 0) (f := α • ξ) (by omega)
  funext z x
  rw [planeSquare,packetSquare,tsum_eq_single (0:ℤ)]
  · simp [he d hd]
  intro b hb
  simp [he b hb]

lemma pair_zero (D : Cylinder) (h : ℝ) (ξ : Wave) (α : ℂ) (V : Packet 1) :
    packetPair (planeSquare D h ξ α) V = (bracket (Quartic.forcing D h ξ α) (V 0 0)).re := by
  rw [packetPair,Fin.sum_univ_one,tsum_eq_single (0:ℤ),at_zero]
  intro b hb
  simp [outside D h ξ α hb,bracket,cylInt]

lemma cubic (D : Cylinder) (h : ℝ) (ξ : Wave) (α : ℂ) :
    packetPair (planeSquare D h ξ α) (one (0:Fin 1) ξ α) =
      (bracket (Quartic.forcing D h ξ α) (Quartic.realWave ξ α)).re := by
  rw [pair_zero,one_eq]

end Corner.CenterBlocks
