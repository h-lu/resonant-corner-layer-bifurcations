module
public import Resonant.HarmonicBlock.Basis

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

lemma block_sum (i : Fin r) (m : ℕ) (f : Wave) (T : ℤ → Wave → ℂ)
    (he : ∀ d, T d 0 = 0)
    (ha : ∀ d, T d (f + star f) = T d f + T d (star f)) :
    (∑' d, T d (pair i m f i d)) = T m f + T (-(m:ℤ)) (star f) := by
  rw [tsum_eq_sum (s := {(m:ℤ),-(m:ℤ)})]
  · by_cases hm : m = 0
    · subst m
      simp [base,ha]
    have hn : (m:ℤ) ≠ -(m:ℤ) := by omega
    rw [Finset.sum_insert (by simpa using hn),Finset.sum_singleton,
      pos (Nat.pos_of_ne_zero hm),neg (Nat.pos_of_ne_zero hm)]
  intro d hd
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hd
  simp [eval,hd.1,hd.2,he]

lemma collapsed (i : Fin r) (m : ℕ) (f : Wave) (T : Fin r → ℤ → Wave → ℂ)
    (he : ∀ j d, T j d 0 = 0)
    (ha : ∀ d, T i d (f + star f) = T i d f + T i d (star f))
    (hs : T i (-(m:ℤ)) (star f) = (starRingEnd ℂ) (T i m f)) :
    (∑ j, (∑' d, T j d (pair i m f j d)).re) = 2*(T i m f).re := by
  rw [Finset.sum_eq_single i]
  · rw [block_sum i m f (T i) (he i) ha,hs,Complex.add_re,Complex.conj_re,two_mul]
  · intro j _ hj
    simp [eval,hj,he]
  simp

lemma mass (hu : RealPacket M u) (hf : rapidWave f) (i : Fin r) (m : ℕ) :
    packetPair u (pair i m f) = 2 * (bracket (u i m) f).re := by
  refine collapsed i m f (fun j d => bracket (u j d))
    (fun j d => Quartic.bracket_zero (rapid hu _ _))
    (fun d => Quartic.bracket_add (rapid hu _ _) hf (star_rapid hf)) ?_
  rw [mirror hu,bracket_star]

lemma form (P : Packets.System v M h) (hu : RealPacket M u) (hf : rapidWave f)
    (i : Fin r) (m : ℕ) :
    packetForm v M h u (pair i m f) = 2 * (cylinderForm v (M i) h m (u i m) f).re := by
  have hh := collapsed i m f (fun j d => cylinderForm v (M j) h d.natAbs (u j d))
  rw [Int.natAbs_neg,Int.natAbs_natCast] at hh
  refine hh ?_ (fun d => Quartic.form_add ((P.bound i).data P.matchProfile _)
    (rapid hu _ _) hf (star_rapid hf)) ?_
  · intro j d
    have he := Quartic.form_mul ((P.bound j).data P.matchProfile d.natAbs)
      (rapid hu j d) zero_rapid 0
    rwa [zero_smul,zero_mul] at he
  rw [mirror hu,cylinderForm,cylinderForm,conj_wave (rapid hu _ _),conj_wave hf,form_star]

end Corner.HarmonicBlock
