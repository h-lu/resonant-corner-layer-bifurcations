module
public import Resonant.CenterBlocks.Three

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

lemma component_inverse (P : Packets.System v M h) (he : MFrame v M h A e)
    (hy : ModelInverseSquare v M h e x y) (ha : Centers.admissible (M i) m)
    (ho : ∀ j, e j i m = 0) (hg : Quartic.Gap v (M i) h m) :
    CInverse v (M i) h m (packetSquare M h (packetSum e x) i m) (y i m) := by
  have h₀ (f : Wave) (j : Fin k) : bracket (e j i m) f = 0 := by
    rw [ho]
    simp [bracket,cylInt]
  exact ⟨rapid hy.1 i m,fun f hf => test P he hy ha hf (h₀ f),hg.regular⟩

variable (R : CenterRank.Selected v D L ψ h n m A) (hm : 0 < m)
    (he : MFrame v (single D) h A T)
include R hm

lemma active : D.toroidal = true := R.active.resolve_right hm.ne'

lemma allowed : Quartic.Allowed v D h m :=
  ⟨R.cc.calibrated,R.cc.valid,R.other 0 (Or.inr rfl) (by omega),
    R.other (2*m) (Or.inl (active R hm)) (by omega)⟩

include he

lemma inverse (hy : ModelInverseSquare v (single D) h T x V)
    (j : ℕ) (hj : j ≠ m) :
    CInverse v (single D 0) h j (packetSquare (single D) h (packetSum T x) 0 j) (V 0 j) := by
  obtain ⟨P⟩ := R.system
  have ha : Centers.admissible (single D 0) j := Or.inl (active R hm)
  have ho (i : Fin k) : T i 0 (j:ℤ) = 0 :=
    column_off R hm he i (j:ℤ) (by rw [Int.natAbs_natCast]; exact hj)
  exact component_inverse (i := 0) (m := j) P he hy ha ho (R.other j ha hj)

lemma source_inverses (hx : packetSum T x = pair 0 m f)
    (hy : ModelInverseSquare v (single D) h T x V) :
    CInverse v D h 0 (sourceK D h f + sourceK D h f) (V 0 0) ∧
    CInverse v D h (2*m) (sourceW D h f) (V 0 (2*m:ℕ)) := by
  have h₁ := inverse R hm he hy 0 (by omega)
  have h₂ := inverse R hm he hy (2*m) (by omega)
  rw [hx,Nat.cast_zero,factor_zero hm] at h₁
  rw [hx,factor_twice hm] at h₂
  exact ⟨h₁,h₂⟩

omit R hm he in
lemma double (Z : Realization v D h 0) (hf : rapidWave f)
    (hg : CInverse v D h 0 (f + f) g) (hp : pairingValue v D h 0 f a) :
    (bracket g f).re = a + a := by
  obtain ⟨w,hw,he⟩ := hp
  rw [Quartic.inverse_symm Z (add_rapid hf hf) hg hw,← Quartic.bracket_conj hw.1
    (add_rapid hf hf),Complex.conj_re,Quartic.bracket_add hw.1 hf hf,
    ← Quartic.bracket_conj hf hw.1,he,Complex.conj_ofReal,Complex.add_re,Complex.ofReal_re]

lemma torus_fourth (hf : rapidWave f) (hx : packetSum T x = pair 0 m f)
    (hj : ModelCoefficients v (single D) h T x J) :
    RealQuartic v D h m f (2*J 4) := by
  obtain ⟨P⟩ := R.system
  obtain ⟨Y,hY,hb⟩ := hj.2.2.2.2
  obtain ⟨h₁,h₂⟩ := source_inverses R hm he hx hY
  obtain ⟨hk,hw⟩ := Quartic.sources R.cc.valid hf
  obtain ⟨a,ha,_⟩ := Quartic.pairing R.cc.calibrated R.cc.valid (allowed R hm).zero.regular hk
  have h₃ := double ((P.bound 0).data P.matchProfile 0) hk h₁ ha
  have h₄ := Quartic.real_value ((P.bound 0).data P.matchProfile (2*m)) hw h₂
  refine ⟨a,_,ha,⟨_,h₂,h₄⟩,?_⟩
  rw [hx,pair_three P.S R.cc.valid (active R hm) hf hY.1,h₃,
    ← Quartic.bracket_conj hw h₂.1,Complex.conj_re] at hb
  linarith

end Corner.CenterBlocks
