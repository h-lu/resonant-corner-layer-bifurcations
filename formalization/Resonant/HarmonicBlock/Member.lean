module
public import Resonant.HarmonicBlock.Weak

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

lemma solves_pair (P : Packets.System v M h) (hf : Weak v (M i) h m a f) :
    PacketFrame.Solves v M h a (pair i m f) := by
  apply solves
  intro j d
  let R := (P.bound j).data P.matchProfile d.natAbs
  by_cases hj : j = i
  · subst j
    by_cases hd : d.natAbs = m
    · subst m
      rw [eval,ite_eq_left rfl]
      apply Weak.add R
      · split
        · exact hf
        · exact zero R a
      split
      · exact hf.conj
      · exact zero R a
    rw [away hd]
    exact zero R a
  rw [eval,ite_eq_right hj]
  exact zero R a

lemma lift (P : Packets.System v M h) (hm : Centers.admissible (M i) m)
    (ha : a ∈ A) (hf : CMode v (M i) h m a f) (α : ℂ) :
    pair i m (α • f) ∈ PacketSpace.band v M h A := by
  have he := (weak hf).mul ((P.bound i).data P.matchProfile m) α
  exact PacketSpace.weak_mem P ha (real he.1 hm) (solves_pair P he)

lemma both (P : Packets.System v M h) (hm : Centers.admissible (M i) m)
    (ha : a ∈ A) (hb : b ∈ A) (hf : CMode v (M i) h m a f) (hg : CMode v (M i) h m b g)
    (he : Quartic.Spans f g ξ) : pair i m ξ ∈ PacketSpace.band v M h A := by
  obtain ⟨α,β,rfl⟩ := he
  rw [map_add]
  exact (PacketSpace.band v M h A).add_mem (lift P hm ha hf α) (lift P hm hb hg β)

end Corner.HarmonicBlock
