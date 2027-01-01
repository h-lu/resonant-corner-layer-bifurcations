module
public import Resonant.HarmonicBlock.Basic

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

def Weak (v : Normal) (M : Cylinder) (h : ℝ) (m : ℕ) (a : ℝ) (f : Wave) :=
  rapidWave f ∧ ∀ w, rapidWave w → cylinderForm v M h m w f = (a:ℂ) * bracket w f

lemma weak (hf : CMode v D h m a f) : Weak v D h m a f := ⟨hf.1,hf.2.2⟩

lemma Weak.conj (hf : Weak v D h m a f) : Weak v D h m a (star f) := by
  refine ⟨star_rapid hf.1,fun w hw => ?_⟩
  have hh := hf.2 (star w) (star_rapid hw)
  have he := form_star v D h m (waveJet (star w)) (waveJet f)
  rw [← conj_wave (star_rapid hw),← conj_wave hf.1,star_star] at he
  change cylinderForm v D h m w (star f) = (starRingEnd ℂ) (cylinderForm v D h m (star w) f) at he
  rw [he,hh,map_mul,Complex.conj_ofReal,← bracket_star,star_star]

lemma Weak.add (R : Realization v D h m) (hf : Weak v D h m a f) (hg : Weak v D h m a g) :
    Weak v D h m a (f+g) := by
  refine ⟨add_rapid hf.1 hg.1,fun w hw => ?_⟩
  rw [Quartic.form_add R hw hf.1 hg.1,Quartic.bracket_add hw hf.1 hg.1,hf.2 _ hw,hg.2 _ hw,mul_add]

lemma Weak.mul (R : Realization v D h m) (hf : Weak v D h m a f) (α : ℂ) :
    Weak v D h m a (α • f) := by
  refine ⟨smul_rapid hf.1 α,fun w hw => ?_⟩
  rw [Quartic.form_mul R hw hf.1 α,Quartic.bracket_mul hw hf.1,hf.2 _ hw,mul_left_comm]

lemma zero (R : Realization v D h m) (a : ℝ) : Weak v D h m a 0 := by
  refine ⟨zero_rapid,fun w hw => ?_⟩
  have he := Quartic.form_mul R hw zero_rapid 0
  rw [zero_smul,zero_mul] at he
  rw [he,Quartic.bracket_zero hw,mul_zero]

lemma solves (hu : ∀ i d, Weak v (M i) h d.natAbs a (u i d)) : PacketFrame.Solves v M h a u := by
  intro w hw
  rw [packetForm,packetPair,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp_rw [(hu i _).2 _ (rapid hw i _),tsum_mul_left]
  simp

end Corner.HarmonicBlock
