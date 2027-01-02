module
public import Resonant.PacketSpace.Coefficient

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

def pair (i : Fin r) (m : ℕ) : Wave →ₗ[ℝ] Packet r where
  toFun f j d := if j = i then (if d = m then f else 0) +
    (if d = -(m:ℤ) then star f else 0) else 0
  map_add' f g := by
    funext j d
    simp only [Pi.add_apply,star_add]
    split_ifs <;> abel
  map_smul' a f := by
    funext j d
    simp only [Pi.smul_apply,RingHom.id_apply,star_smul,star_trivial]
    split_ifs <;> simp [smul_add]

lemma eval (i : Fin r) (m : ℕ) (f : Wave) (j : Fin r) (d : ℤ) :
    pair i m f j d = if j = i then (if d = m then f else 0) +
      (if d = -(m:ℤ) then star f else 0) else 0 := rfl

lemma away (hn : d.natAbs ≠ m) : pair i m f j d = 0 := by
  have hp : d ≠ m := fun he => hn (by rw [he,Int.natAbs_natCast])
  have hq : d ≠ -(m:ℤ) := fun he => hn (by rw [he,Int.natAbs_neg,Int.natAbs_natCast])
  simp [eval,hp,hq]

lemma base (i : Fin r) (f : Wave) : pair i 0 f i 0 = f + star f := by simp [eval]

lemma pos (hm : 0 < m) (i : Fin r) (f : Wave) : pair i m f i m = f := by
  have h : (m:ℤ) ≠ -(m:ℤ) := by omega
  simp [eval,h]

lemma neg (hm : 0 < m) (i : Fin r) (f : Wave) : pair i m f i (-(m:ℤ)) = star f := by
  have h : -(m:ℤ) ≠ m := by omega
  simp [eval,h]

lemma reflected (i : Fin r) (m : ℕ) (f : Wave) (j : Fin r) (d : ℤ) :
    pair i m f j (-d) = star (pair i m f j d) := by
  rw [eval,eval]
  simp only [neg_eq_iff_eq_neg,neg_neg]
  split_ifs <;> simp [star_add,add_comm]

lemma real (hf : rapidWave f) (hm : Centers.admissible (M i) m) : RealPacket M (pair i m f) := by
  intro j
  refine ⟨((finite_singleton (-(m:ℤ))).insert (m:ℤ)).subset ?_,fun d => ⟨?_,reflected i m f j d,?_⟩⟩
  · intro d hd
    by_contra he
    simp only [mem_insert_iff,mem_singleton_iff,not_or] at he
    exact hd (by simp [eval,he.1,he.2])
  · rw [eval]
    split_ifs
    exacts [add_rapid hf (star_rapid hf),add_rapid hf zero_rapid,
      add_rapid zero_rapid (star_rapid hf),add_rapid zero_rapid zero_rapid,zero_rapid]
  intro ht hd
  by_cases h : j = i
  · subst j
    exact away (by rw [hm.resolve_left (by simp [ht])]; omega)
  simp [eval,h]

end Corner.HarmonicBlock
