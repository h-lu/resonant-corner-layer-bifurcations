module
public import Resonant.CenterRank.Band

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

lemma mem (P : Packets.System v M h) (he : MFrame v M h A e) (x : E k) :
    packetSum e x ∈ PacketSpace.band v M h A := by
  rw [← PacketSpace.frame_eq P he]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self i))

lemma onto (P : Packets.System v M h) (he : MFrame v M h A e)
    (hu : u ∈ PacketSpace.band v M h A) : ∃ x : E k, packetSum e x = u := by
  rw [← PacketSpace.frame_eq P he] at hu
  obtain ⟨a,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hu
  exact ⟨WithLp.toLp 2 a,rfl⟩

lemma norm_sq (S : Scale) (he : MFrame v M h A e) (x : E k) :
    packetPair (packetSum e x) (packetSum e x) = ‖x‖^2 := by
  rw [pair_coord he _ _ S,EuclideanSpace.norm_sq_eq]
  simp [Real.norm_eq_abs,sq]

lemma zero (P : Packets.System v M h) (he : MFrame v M h A e)
    (hu : u ∈ PacketSpace.band v M h A) (hw : RealPacket M w) (hp : MPerp e w) :
    packetPair u w = 0 := by
  obtain ⟨x,rfl⟩ := onto P he hu
  rw [pair_sum he.2.1 x hw P.S]
  simp [show ∀ j, packetPair (e j) w = 0 from hp]

lemma plane (R : CenterRank.Selected v D L ψ h n 0 A) (he : MFrame v (single D) h A T) (x : E k) :
    ∃ α, packetSum T x = one (0:Fin 1) (ψ h n 0) α ∧ ‖x‖^2 = 2*‖α‖^2 := by
  obtain ⟨P⟩ := R.system
  have he' := mem P he x
  rw [R.one_eq] at he'
  obtain ⟨α,ha⟩ := he'
  exact ⟨α,ha.symm,by rw [← norm_sq P.S he,← ha,one_mass (single D) 0 (Quartic.travel R.cc.frame)]⟩

lemma torus (R : CenterRank.Selected v D L ψ h n m A) (hm : 0 < m)
    (he : MFrame v (single D) h A T) (x : E k) :
    ∃ α β, packetSum T x = two (0:Fin 1) m (ψ h n m) (α,β) ∧
      ‖x‖^2 = 2*(‖α‖^2+‖β‖^2) := by
  obtain ⟨P⟩ := R.system
  have he' := mem P he x
  rw [R.two_eq hm] at he'
  obtain ⟨⟨α,β⟩,ha⟩ := he'
  exact ⟨α,β,ha.symm,by rw [← norm_sq P.S he,← ha,two_mass (M := single D)
    (i := (0:Fin 1)) R.active hm (Quartic.travel R.cc.frame)]⟩

end Corner.CenterBlocks
