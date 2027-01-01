module
public import Resonant.PacketFrame.Basis

@[expose] public noncomputable section
namespace Corner.PacketSpace
open Set Filter Topology MeasureTheory Meridian Packets
open scoped Classical ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 420000
variable {r k n N : ℕ} {v : Normal} {M : Fin r → Cylinder} {h a b t l s : ℝ}
  {A : Set ℝ} {e : Fin k → Packet r} {u w y z : Packet r} {x : E k}
  {S : Scale} {P : Packets.System v M h}

open Module PacketFrame

def band (v : Normal) (M : Fin r → Cylinder) (h : ℝ) (A : Set ℝ) : Submodule ℝ (Packet r) :=
  Submodule.span ℝ {u | ∃ b ∈ A, MMode v M h b u}

lemma mem (hb : b ∈ A) (hu : MMode v M h b u) : u ∈ band v M h A :=
  Submodule.subset_span ⟨b,hb,hu⟩

lemma weak_mem (P : Packets.System v M h) (hb : b ∈ A) (hu : RealPacket M u)
    (he : PacketFrame.Solves v M h b u) : u ∈ band v M h A := by
  by_cases hn : u = 0
  · rw [hn]
    exact Submodule.zero_mem _
  obtain ⟨a,ha,ht⟩ := PacketFrame.normalize P hu hn he
  exact (inv_smul_smul₀ ha.ne' u) ▸ (band v M h A).smul_mem a⁻¹ (mem hb ht)

lemma independent (S : Scale) (he : ∀ i, RealPacket M (e i))
    (ho : ∀ i j, packetPair (e i) (e j) = if i = j then 1 else 0) :
    LinearIndependent ℝ e := by
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  let x : E k := WithLp.toLp 2 c
  have hx : packetSum e x = 0 := hc
  have h₁ := pair_sum he x (he j) S
  rw [hx] at h₁
  have hz : packetPair 0 (e j) = 0 := by simp [packetPair,bracket]
  simpa only [hz,ho,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte]
    using h₁.symm

lemma span_eq (hF : MFrame v M h A e)
    (he : ∀ i, e i ∈ band v M h A) :
    Submodule.span ℝ (Set.range e) = band v M h A := by
  apply le_antisymm (Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact he i))
  apply Submodule.span_le.mpr
  rintro u ⟨b,hb,hu⟩
  obtain ⟨x,rfl⟩ := hF.2.2.2 _ hb _ hu
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
    (Submodule.subset_span (mem_range_self i))

end Corner.PacketSpace
