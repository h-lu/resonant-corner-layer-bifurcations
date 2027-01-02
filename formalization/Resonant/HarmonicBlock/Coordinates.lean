module
public import Resonant.HarmonicBlock.Read
public import Resonant.Quartic.One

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

def one (i : Fin r) (ξ : Wave) : ℂ →ₗ[ℝ] Packet r where
  toFun α := pair i 0 (α • ξ)
  map_add' α β := by rw [add_smul,map_add]
  map_smul' a α := by rw [smul_assoc,map_smul,RingHom.id_apply]

def two (i : Fin r) (m : ℕ) (ξ : Wave) : ℂ × ℂ →ₗ[ℝ] Packet r where
  toFun z := pair i m (z.1 • ξ + star z.2 • star ξ)
  map_add' z w := by
    simp only [Prod.fst_add,Prod.snd_add,star_add,add_smul,map_add]
    abel
  map_smul' a z := by
    simp only [Prod.smul_fst,Prod.smul_snd,star_smul,star_trivial,smul_assoc,RingHom.id_apply,
      ← smul_add,map_smul]

lemma one_value (i : Fin r) (ξ : Wave) (α : ℂ) :
    one i ξ α i 0 = α • ξ + star α • star ξ := by
  change pair i 0 (α • ξ) i 0 = _
  rw [base,star_smul]

lemma two_value (i : Fin r) (hm : 0 < m) (ξ : Wave) (α β : ℂ) :
    two i m ξ (α,β) i m = α • ξ + star β • star ξ := pos hm _ _

lemma one_inj (i : Fin r) (F : Quartic.Duo ξ (star ξ)) : Function.Injective (one i ξ) := by
  intro α β he
  have h := congrArg (fun u : Packet r => bracket ξ (u i 0)) he
  rwa [one_value,one_value,(coords F ..).1,(coords F ..).1] at h

lemma two_inj (i : Fin r) (hm : 0 < m) (F : Quartic.Duo ξ (star ξ)) :
    Function.Injective (two i m ξ) := by
  rintro ⟨α,β⟩ ⟨x,y⟩ he
  have h := congrArg (fun u : Packet r => u i m) he
  rw [two_value _ hm,two_value _ hm] at h
  have h₁ := congrArg (bracket ξ) h
  have h₂ := congrArg (bracket (star ξ)) h
  rw [(coords F ..).1,(coords F ..).1] at h₁
  rw [(coords F ..).2,(coords F ..).2] at h₂
  exact Prod.ext h₁ (star_injective h₂)

lemma one_real (M : Fin r → Cylinder) (i : Fin r) (hf : rapidWave ξ) (α : ℂ) :
    RealPacket M (one i ξ α) := real (smul_rapid hf α) (.inr rfl)

lemma two_real (hi : Centers.admissible (M i) m) (hf : rapidWave ξ) (α β : ℂ) :
    RealPacket M (two i m ξ (α,β)) :=
  real (add_rapid (smul_rapid hf α) (smul_rapid (star_rapid hf) (star β))) hi

lemma one_eq (i : Fin r) (ξ : Wave) (α : ℂ) :
    one i ξ α i 0 = Quartic.realWave ξ α := by
  rw [one_value,← star_smul]
  rfl

lemma two_eq (i : Fin r) (hm : 0 < m) (ξ : Wave) (α β : ℂ) :
    two i m ξ (α,β) i m = twoWave ξ α β := two_value i hm ξ α β

end Corner.HarmonicBlock
