module
public import Resonant.PacketSpace.Span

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

lemma rank_of_count (P : Packets.System v M h) (hc : MCount v M h A k) :
    finrank ℝ (band v M h A) = k := by
  obtain ⟨e,hF,d,hd⟩ := PacketFrame.basis P hc
  rw [← span_eq hF (fun i => mem (hd i).1 (hd i).2),
    finrank_span_eq_card (independent P.S hF.2.1 hF.2.2.1),Fintype.card_fin]

def sizes (v : Normal) (M : Fin r → Cylinder) (h : ℝ) (A : Set ℝ) :=
  {k : ℕ | ∃ a : Fin k → ℝ, ∃ e : Fin k → Packet r,
    (∀ i, a i ∈ A ∧ MMode v M h (a i) (e i)) ∧
    ∀ i j, i ≠ j → packetPair (e i) (e j) = 0}

lemma upper (S : Scale) [FiniteDimensional ℝ (band v M h A)]
    (hk : k ∈ sizes v M h A) : k ≤ finrank ℝ (band v M h A) := by
  obtain ⟨a,e,he,ho⟩ := hk
  have hf := independent S (fun i => (he i).2.1) (fun i j => by
    split
    · subst j
      exact (he i).2.2.1
    · exact ho _ _ ‹_›)
  have hs : Submodule.span ℝ (Set.range e) ≤ band v M h A := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact mem (he j).1 (he j).2
  have ht := Submodule.finrank_mono hs
  rwa [finrank_span_eq_card hf,Fintype.card_fin] at ht

theorem count (P : Packets.System v M h) [FiniteDimensional ℝ (band v M h A)] :
    MCount v M h A (finrank ℝ (band v M h A)) := by
  have hn : (sizes v M h A).Nonempty :=
    ⟨0,0,0,fun j => Fin.elim0 j,fun j => Fin.elim0 j⟩
  have hb : BddAbove (sizes v M h A) := ⟨_,fun _ => upper P.S⟩
  have hc : MCount v M h A (sSup (sizes v M h A)) :=
    ⟨Nat.sSup_mem hn hb,fun _ => le_csSup hb⟩
  rwa [rank_of_count P hc]

lemma frame_eq (P : Packets.System v M h) (hF : MFrame v M h A e) :
    Submodule.span ℝ (Set.range e) = band v M h A := by
  have := FiniteDimensional.span_of_finite ℝ (Set.finite_range e)
  refine (Submodule.eq_of_le_of_finrank_le ?_ ?_).symm
  · apply Submodule.span_le.mpr
    rintro w ⟨b,hb,hw⟩
    obtain ⟨x,rfl⟩ := hF.2.2.2 _ hb _ hw
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
      (Submodule.subset_span (mem_range_self i))
  rw [rank_of_count P hF.1,finrank_span_eq_card (independent P.S hF.2.1 hF.2.2.1),Fintype.card_fin]

end Corner.PacketSpace
