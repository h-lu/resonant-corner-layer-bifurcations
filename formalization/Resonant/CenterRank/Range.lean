module
public import Resonant.CenterRank.Capture

@[expose] public noncomputable section
namespace Corner.CenterRank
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

lemma reality (F : Quartic.Duo ξ (star ξ)) (hf : Quartic.Spans ξ (star ξ) f)
    (hs : star f = f) : ∃ α : ℂ, f = α • ξ + star α • star ξ := by
  have he := bracket_star ξ f
  rw [hs] at he
  exact ⟨bracket ξ f,by rw [← Complex.star_def] at he; rw [← he]; exact reconstruct F hf⟩

lemma Selected.one_eq (R : Selected v D L ψ h n 0 A) :
    PacketSpace.band v (single D) h A = LinearMap.range (one (0 : Fin 1) (ψ h n 0)) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro V ⟨a,ha,hV⟩
    have hs := mirror hV.1 0 0
    rw [neg_zero] at hs
    have ht := R.spans ha hV
    rw [Nat.cast_zero] at ht
    obtain ⟨α,he⟩ := reality (Quartic.travel R.cc.frame) ht hs.symm
    refine ⟨α,(R.recover ha hV (one_real _ 0 R.cc.frame.1 α) (fun _ hd =>
      away (i := (0:Fin 1)) (j := 0) (f := α • ψ h n 0) hd) ?_).symm⟩
    rw [Nat.cast_zero,one_value,he]
  rintro V ⟨α,rfl⟩
  exact R.member (f := α • ψ h n 0) ⟨α,0,by simp⟩

lemma Selected.two_eq (R : Selected v D L ψ h n m A) (hm : 0 < m) :
    PacketSpace.band v (single D) h A = LinearMap.range (two (0 : Fin 1) m (ψ h n m)) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro V ⟨a,ha,hV⟩
    obtain ⟨α,β,he⟩ := R.spans ha hV
    refine ⟨(α,star β),(R.recover ha hV
      (two_real (i := (0:Fin 1)) R.active R.cc.frame.1 α (star β)) (fun _ hd =>
        away (i := (0:Fin 1)) (j := 0) (f := α • ψ h n m + star (star β) • star (ψ h n m)) hd) ?_).symm⟩
    rw [two_value _ hm,star_star,he]
  rintro V ⟨⟨α,β⟩,rfl⟩
  exact R.member (f := α • ψ h n m + star β • star (ψ h n m)) ⟨α,star β,rfl⟩

lemma Selected.one_count (R : Selected v D L ψ h n 0 A) : MCount v (single D) h A 2 := by
  obtain ⟨P⟩ := R.system
  have : FiniteDimensional ℝ (PacketSpace.band v (single D) h A) := by
    rw [R.one_eq]
    infer_instance
  have hc := PacketSpace.count (A := A) P
  rwa [R.one_eq,LinearMap.finrank_range_of_inj (one_inj _ (Quartic.travel R.cc.frame)),
    Complex.finrank_real_complex] at hc

lemma Selected.two_count (R : Selected v D L ψ h n m A) (hm : 0 < m) :
    MCount v (single D) h A 4 := by
  obtain ⟨P⟩ := R.system
  have : FiniteDimensional ℝ (PacketSpace.band v (single D) h A) := by
    rw [R.two_eq hm]
    infer_instance
  have hc := PacketSpace.count (A := A) P
  rw [R.two_eq hm,LinearMap.finrank_range_of_inj (two_inj _ hm (Quartic.travel R.cc.frame)),
    Module.finrank_prod,Complex.finrank_real_complex] at hc
  exact hc

end Corner.CenterRank
