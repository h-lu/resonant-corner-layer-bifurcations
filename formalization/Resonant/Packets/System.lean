module
public import Resonant.Packets.Finite

@[expose] public noncomputable section
namespace Corner.Packets
open Set Filter Topology MeasureTheory
open scoped ContDiff Classical ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 350000
variable {f g f₀ g₀ : Wave} {U V W : WaveJet} {D : Cylinder} {v : Normal}
  {a b c h z x t ε : ℝ} {s : ℂ} {r k n : ℕ} {p q : ℝ × ℝ}

open Meridian
variable {M : Fin r → Cylinder} {u w u₀ u₁ : Packet r} {i j : Fin r} {l m d : ℤ}
  {Y Y₀ Y₁ W₀ : FormPacket r} {S : Scale} {α β : ℂ} {e : Fin k → Packet r}

structure System (v : Normal) (M : Fin r → Cylinder) (h : ℝ) where
  S : Scale
  matchProfile : S.L.potential = v.lower
  valid : ∀ i, Strip.Valid (M i) h

abbrev Coeff (S : Scale) (r : ℕ) := Fin r → ℤ → graph S.A

def encode (S : Scale) (U : WaveJet) : graph S.A :=
  if h : WaveDomain U then realize S h else 0

def code (S : Scale) (Y : FormPacket r) : Coeff S r := fun i m => encode S (Y i m)
def fields (S : Scale) (u : Packet r) := code S (packetJet u)

lemma encoded (S : Scale) (hU : WaveDomain U) : Represents (encode S U) U := by
  rw [encode,dite_eq_left hU]
  exact represent _ _

lemma encoded_val {y : graph S.A} (hy : Represents y U) : encode S U = y :=
  J_injective S.L S.A ((encoded S (hy.domain S)).val.eq hy.val)

lemma encoded_rapid (S : Scale) (hf : rapidWave f) : encode S (waveJet f) = Meridian.lift S hf :=
  encoded_val (lifted _ _)

lemma encoded_zero (S : Scale) : encode S zeroJet = 0 := encoded_val (Represents.zero _)

lemma encoded_unique (hU : WaveDomain U) (hV : WaveDomain V) (S : Scale)
    (he : WaveEqual U.val V.val) : encode S U = encode S V :=
  jet_ext (encoded _ hU) (encoded _ hV) he S.L

lemma same_iff (hU : WaveDomain U) (hV : WaveDomain V) (S : Scale) :
    U.same V ↔ encode S U = encode S V := by
  refine ⟨fun h => encoded_unique hU hV S h.1,fun he => ?_⟩
  exact (encoded S hU).same (he.symm ▸ encoded S hV)

lemma jet_domain (hY : realDomain M Y) (i : Fin r) (m : ℤ) : WaveDomain (Y i m) :=
  ((hY i).1 m).1

lemma coded (S : Scale) (hY : realDomain M Y) (i : Fin r) (m : ℤ) :
    Represents (code S Y i m) (Y i m) := encoded _ (jet_domain hY i m)

lemma same_packet (hY : realDomain M Y) (hW : realDomain M W₀) (S : Scale) :
    SamePacket Y W₀ ↔ code S Y = code S W₀ := by
  refine ⟨fun h => funext fun i => funext fun m => (same_iff (jet_domain hY i m)
    (jet_domain hW i m) S).mp (h i m),fun h i m => ?_⟩
  exact (same_iff (jet_domain hY i m) (jet_domain hW i m) S).mpr (congrFun (congrFun h i) m)

lemma field_at (S : Scale) (hu : RealPacket M u) (i : Fin r) (m : ℤ) :
    fields S u i m = Meridian.lift S (rapid hu i m) := encoded_rapid _ _

lemma field_val (S : Scale) (hu : RealPacket M u) (i : Fin r) (m : ℤ) :
    J S.A (fields S u i m) = rep (u i m) := by rw [field_at S hu,J_lift]

lemma field_injective (hu : RealPacket M u) (hw : RealPacket M w) (S : Scale)
    (he : fields S u = fields S w) : u = w := by
  funext i m
  exact rapid_ext (rapid hu i m) (rapid hw i m)
    (((same_packet (embedded hu) (embedded hw) S).mpr he i m).1)

namespace System

variable (P : System v M h)

def bound (i : Fin r) := (P.valid i).bound P.S
def main (i : Fin r) := Strip.central P.S (M i) h + Strip.patch P.S (M i) h
def mode (i : Fin r) (m : ℤ) := (P.bound i).problem m.natAbs

lemma form (i : Fin r) (m : ℤ) {y w : graph P.S.A} (hu : Represents y U) (hw : Represents w W) :
    (period:ℂ) * jetForm v (M i) h m.natAbs U W = ⟪y,(P.mode i m).T w⟫_ℂ :=
  (P.valid i).form P.matchProfile _ hu hw

lemma regular (i : Fin r) (m : ℤ) : Meridian.Regular (P.mode i m) :=
  Orbit.regular _ _

lemma mode_eq (i : Fin r) (m : ℤ) :
    (P.mode i m).T = plus P.S (P.main i) ((h*m.natAbs)^2) := rfl

end System


end Corner.Packets
