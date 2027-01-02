module
public import Resonant.Packets.Square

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

open Function

lemma rapid (hu : RealPacket M u) (i : Fin r) (m : ℤ) : rapidWave (u i m) := ((hu i).2 m).1

lemma mirror (hu : RealPacket M u) (i : Fin r) (m : ℤ) : u i (-m) = star (u i m) :=
  ((hu i).2 m).2.1

lemma on_plane (hu : RealPacket M u) (hp : (M i).toroidal = false) (hm : m ≠ 0) :
    u i m = 0 := ((hu i).2 m).2.2 hp hm

lemma zero (M : Fin r → Cylinder) : RealPacket M 0 := by
  intro i
  refine ⟨by simp,fun m => ⟨zero_rapid,?_,fun _ _ => rfl⟩⟩
  change (0 : Wave) = star (0:Wave)
  rw [star_zero]

lemma add (hu : RealPacket M u) (hw : RealPacket M w) : RealPacket M (u+w) := by
  intro i
  refine ⟨((hu i).1.union (hw i).1).subset (support_add _ _),
    fun m => ⟨add_rapid (rapid hu _ _) (rapid hw _ _),?_,?_⟩⟩
  · change u i (-m) + w i (-m) = star (u i m + w i m)
    rw [mirror hu,mirror hw,star_add]
  · intro hp hm
    simp [on_plane hu hp hm,on_plane hw hp hm]

lemma smul (hu : RealPacket M u) (a : ℝ) : RealPacket M (a • u) := by
  intro i
  refine ⟨(hu i).1.subset (fun m hm he => hm (by simp [he])),
    fun m => ⟨?_,?_,?_⟩⟩
  · change rapidWave (a • u i m)
    rw [← Complex.coe_smul]
    exact smul_rapid (rapid hu _ _) _
  · change a • u i (-m) = star (a • u i m)
    rw [mirror hu,star_smul,star_trivial a]
  · intro hp hm
    simp [on_plane hu hp hm]

lemma sub (hu : RealPacket M u) (hw : RealPacket M w) : RealPacket M (u-w) := by
  simpa [sub_eq_add_neg] using add hu (smul hw (-1))

lemma sum {ι : Type*} (I : Finset ι) {u : ι → Packet r} (hu : ∀ a ∈ I, RealPacket M (u a)) :
    RealPacket M (∑ a ∈ I, u a) := by
  induction I using Finset.induction_on with
  | empty => simpa using zero M
  | @insert i I hi ih =>
    rw [Finset.sum_insert hi]
    exact add (hu _ (Finset.mem_insert_self _ _)) (ih fun j hj => hu _ (Finset.mem_insert_of_mem hj))

lemma combination (he : ∀ i, RealPacket M (e i)) (x : E k) : RealPacket M (packetSum e x) :=
  sum _ fun i _ => smul (he i) _

@[simp] lemma jet_zero : waveJet 0 = zeroJet := by
  have hz : dz 0 = 0 := by funext z x; simp [dz]
  have hx : dx 0 = 0 := by funext z x; simp [dx]
  rw [waveJet,hz,hx]
  rfl

@[simp] lemma waveNorm_zero : waveNorm 0 = 0 := by
  rw [Rep.zero.normalized,_root_.norm_zero,zero_div]

@[simp] lemma confine_zero : confine 0 = 0 := by funext z x; simp [confine]

@[simp] lemma distance_refl (U : WaveJet) : jetDistSq U U = 0 := by simp [jetDistSq]

lemma embedded (hu : RealPacket M u) : realDomain M (packetJet u) := by
  intro i
  refine ⟨fun m => ⟨domain (rapid hu _ _),?_,?_⟩,
    summable_on (hu i).1 (fun m hm => ?_)⟩
  · rw [packetJet,waveJet,mirror hu]
    exact EventuallyEq.rfl
  · intro hp hm
    rw [packetJet,waveJet,on_plane hu hp hm]
    exact EventuallyEq.rfl
  · simp [packetJet,hm,zeroJet]

lemma operations (hd : ∀ i, Strip.Valid (M i) h) (hu : RealPacket M u) :
    realDomain M (packetJet u) ∧ RealPacket M (packetSquare M h u) ∧
    ∀ i z x φ, evaluatePacket (packetSquare M h u) i z x φ =
      multiplier (M i) h z x * (evaluatePacket u i z x φ)^2 :=
  ⟨embedded hu,square_real hd hu,fun i => evaluate_square hu i h⟩


end Corner.Packets
