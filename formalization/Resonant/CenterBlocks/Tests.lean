module
public import Resonant.CenterBlocks.Quadratic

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

lemma test (P : Packets.System v M h) (he : MFrame v M h A e)
    (hy : ModelInverseSquare v M h e x y) (hm : Centers.admissible (M i) m)
    (hf : rapidWave f) (hp : ∀ j, bracket (e j i m) f = 0) :
    cylinderForm v (M i) h m f (y i m) =
      bracket f (packetSquare M h (packetSum e x) i m) := by
  let z := packetSquare M h (packetSum e x)
  have hz : RealPacket M z := square_real P.valid (combination he.2.1 x)
  have hr := (P.bound i).data P.matchProfile m
  have hw (α : ℂ) := real (smul_rapid hf α) hm
  have ht (α : ℂ) : MPerp e (pair i m (α • f)) := by
    intro j
    rw [mass (he.2.1 j) (smul_rapid hf α),Quartic.bracket_mul (rapid (he.2.1 j) i m) hf,
      hp,mul_zero,Complex.zero_re,mul_zero]
  have hv (α : ℂ) : (α * cylinderForm v (M i) h m (y i m) f).re =
      (α * bracket (z i m) f).re := by
    have h' : packetForm v M h (pair i m (α • f)) y = packetPair (pair i m (α • f)) z :=
      hy.2.2 _ (hw α) (ht α)
    rw [form_swap P (hw α) hy.1,pair_symm (hw α) hz P.S,form P hy.1 (smul_rapid hf α),
      mass hz (smul_rapid hf α),Quartic.form_mul hr (rapid hy.1 i m) hf,
      Quartic.bracket_mul (rapid hz i m) hf] at h'
    exact mul_left_cancel₀ two_ne_zero h'
  have he' : cylinderForm v (M i) h m (y i m) f = bracket (z i m) f := by
    apply Complex.ext
    · simpa using hv 1
    · simpa using hv Complex.I
  rw [← Quartic.form_conj hr (rapid hy.1 i m) hf,he',Quartic.bracket_conj (rapid hz i m) hf]

lemma column (P : Packets.System v M h) (he : MFrame v M h A e) (j : Fin k) :
    e j ∈ PacketSpace.band v M h A :=
  (PacketSpace.frame_eq P he) ▸ (show e j ∈ Submodule.span ℝ (range e) from
    Submodule.subset_span (mem_range_self j))

lemma column_off (R : CenterRank.Selected v D L ψ h n m A) (hm : 0 < m)
    (he : MFrame v (single D) h A T) (j : Fin k) (d : ℤ) (hd : d.natAbs ≠ m) :
    T j 0 d = 0 := by
  obtain ⟨P⟩ := R.system
  have hb := column P he j
  rw [R.two_eq hm] at hb
  obtain ⟨⟨α,β⟩,hh⟩ := hb
  rw [← hh]
  exact away (i := (0:Fin 1)) (j := 0)
    (f := α • ψ h n m + star β • star (ψ h n m)) hd

end Corner.CenterBlocks
