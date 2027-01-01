module
public import Resonant.CenterBlocks.Coordinates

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

lemma diagonal (P : Packets.System v M h) (he : MFrame v M h A e)
    (hb : ∀ l ∈ A, ∀ u, MMode v M h l u → |l-c| ≤ a) (x : E k) :
    |packetForm v M h (packetSum e x) (packetSum e x) - c*‖x‖^2| ≤ a*‖x‖^2 := by
  obtain ⟨p,hp,d,hd⟩ := PacketFrame.basis P he.1
  obtain ⟨y,hy⟩ := onto P hp (mem P he x)
  rw [← norm_sq P.S he,← hy,form_diagonal P (fun j => (hd j).2) hp,pair_coord hp _ _ P.S,
    Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [show y i * (d i * y i) - c*(y i*y i) = (d i-c)*(y i*y i) by ring,abs_mul,
    abs_of_nonneg (mul_self_nonneg (y i))]
  exact mul_le_mul_of_nonneg_right (hb _ (hd i).1 _ (hd i).2) (mul_self_nonneg _)

lemma quadratic (R : CenterRank.Selected v D L ψ h n m A)
    (he : MFrame v (single D) h A T) (ht : ∀ σ, |L h n m σ| ≤ a) (x : E k) :
    |packetForm v (single D) h (packetSum T x) (packetSum T x)| ≤ a*‖x‖^2 := by
  obtain ⟨P⟩ := R.system
  suffices hh : ∀ l ∈ A, ∀ u, MMode v (single D) h l u → |l-0| ≤ a by
    simpa using diagonal P he hh x
  intro l hl u hu
  obtain ⟨σ,rfl⟩ := R.hit hu (R.narrow _ hl)
  simpa using ht σ

lemma ortho (P : Packets.System v M h) (he : MFrame v M h A e)
    (hw : RealPacket M w) (hp : MPerp e w)
    (hf : rapidWave f) (hm : Centers.admissible (M i) m)
    (hu : ∀ α : ℂ, pair i m (α • f) ∈ PacketSpace.band v M h A) :
    bracket f (w i m) = 0 := by
  have ht (α : ℂ) := zero P he (hu α) hw hp
  have hv (α : ℂ) : (α * bracket (w i m) f).re = 0 := by
    have h := ht α
    rw [pair_symm (real (smul_rapid hf α) hm) hw P.S,mass hw (smul_rapid hf α),
      Quartic.bracket_mul (rapid hw i m) hf] at h
    linarith
  rw [← Quartic.bracket_conj (rapid hw i m) hf]
  have hz : bracket (w i m) f = 0 := by
    apply Complex.ext
    · simpa using hv 1
    · simpa using hv Complex.I
  rw [hz,map_zero]

end Corner.CenterBlocks
