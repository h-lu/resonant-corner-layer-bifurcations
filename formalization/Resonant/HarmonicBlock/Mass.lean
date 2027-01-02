module
public import Resonant.HarmonicBlock.Coordinates

@[expose] public noncomputable section
namespace Corner.HarmonicBlock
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

lemma norm_pair (z : ℂ) : z * star z = ((‖z‖^2 : ℝ):ℂ) := by
  rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq]

lemma weights (F : Quartic.Duo f g) (α β : ℂ) :
    bracket (α • f + β • g) f = star α ∧ bracket (α • f + β • g) g = star β := by
  have h := add_rapid (smul_rapid F.fst α) (smul_rapid F.snd β)
  rw [← Quartic.bracket_conj F.fst h,← Quartic.bracket_conj F.snd h,
    (coords F ..).1,(coords F ..).2]
  exact ⟨rfl,rfl⟩

lemma square (F : Quartic.Duo f g) (α β : ℂ) :
    bracket (α • f + β • g) (α • f + β • g) = ((‖α‖^2+‖β‖^2 : ℝ):ℂ) := by
  have h := add_rapid (smul_rapid F.fst α) (smul_rapid F.snd β)
  rw [Quartic.combine h F.fst F.snd,(weights F ..).1,(weights F ..).2,
    norm_pair,norm_pair,Complex.ofReal_add]

lemma one_mass (M : Fin r → Cylinder) (i : Fin r) (F : Quartic.Duo ξ (star ξ)) (α : ℂ) :
    packetPair (one i ξ α) (one i ξ α) = 2*‖α‖^2 := by
  have ht := one_real M i F.fst α
  have hh := mass ht (smul_rapid F.fst α) i 0
  rw [Nat.cast_zero,Quartic.bracket_mul (rapid ht i 0) F.fst,one_value] at hh
  rw [(weights F ..).1,norm_pair,Complex.ofReal_re] at hh
  exact hh

lemma two_mass (hi : Centers.admissible (M i) m) (hm : 0 < m)
    (F : Quartic.Duo ξ (star ξ)) (α β : ℂ) :
    packetPair (two i m ξ (α,β)) (two i m ξ (α,β)) = 2*(‖α‖^2+‖β‖^2) := by
  have ht := two_real hi F.fst α β
  have hh := mass ht (add_rapid (smul_rapid F.fst α) (smul_rapid F.snd (star β))) i m
  rw [two_value _ hm,square F,norm_star,Complex.ofReal_re] at hh
  exact hh

end Corner.HarmonicBlock
