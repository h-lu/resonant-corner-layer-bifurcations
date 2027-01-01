module
public import Resonant.CenterBlocks.PlaneInverse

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

lemma sum_square (D : Cylinder) (h : ℝ) (m : ℕ) (f : Wave) (d : ℤ) (z x : ℝ) :
    packetSquare (single D) h (pair (0:Fin 1) m f) 0 d z x =
      (multiplier D h z x : ℂ) * (f z x * pair (0:Fin 1) m f 0 (d-m) z x +
        star (f z x) * pair (0:Fin 1) m f 0 (d-(-(m:ℤ))) z x) := by
  unfold packetSquare
  rw [block_sum 0 m f (fun j g => g z x * pair (0:Fin 1) m f 0 (d-j) z x)
    (by simp) (by simp [add_mul])]
  rfl

lemma selfK (D : Cylinder) (h : ℝ) (f : Wave) :
    star (sourceK D h f) = sourceK D h f := by
  funext z x
  simp only [Pi.star_apply,sourceK,star_mul,Complex.star_def,Complex.conj_ofReal,
    starRingEnd_self_apply]
  ring

lemma split (D : Cylinder) (h : ℝ) (m : ℕ) (f : Wave) :
    packetSquare (single D) h (pair (0:Fin 1) m f) =
      pair 0 0 (sourceK D h f) + pair 0 (2*m) (sourceW D h f) := by
  funext j d z x
  rw [Subsingleton.elim j 0,sum_square]
  simp only [Pi.add_apply,eval,ite_true,Nat.cast_zero,neg_zero,selfK,Nat.cast_mul,Nat.cast_ofNat]
  have h₁ : d - m = (m:ℤ) ↔ d = 2*m := by omega
  have h₂ : d - m = -(m:ℤ) ↔ d = 0 := by omega
  have h₃ : d - -(m:ℤ) = (m:ℤ) ↔ d = 0 := by omega
  have h₄ : d - -(m:ℤ) = -(m:ℤ) ↔ d = -(2*m) := by omega
  simp only [h₁,h₂,h₃,h₄]
  split_ifs <;> simp [sourceK,sourceW,star_mul,sq] <;> ring

end Corner.CenterBlocks
