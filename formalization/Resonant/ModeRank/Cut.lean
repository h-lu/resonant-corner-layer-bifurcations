module
public import Resonant.ModeRank.List

@[expose] public noncomputable section
namespace Corner.ModeRank
open Set Filter Topology MeasureTheory Meridian
open scoped Classical ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 460000
open CenterRank (single)

open PacketSpace (band)
open BandRank (Slice)
open HarmonicBlock
open Module
open Centers (admissible)
variable {r k n m i j p : ℕ} {v : Normal} {M : Cylinder} {h a b c t ε δ ρ C : ℝ}
  {A : Set ℝ} {L : Levels} {ψ : Traveling} {σ : Bool}
  {e : Fin k → Packet 1} {u w z : Packet 1} {l : ℤ} {f g : Wave} {α β : ℂ}
  {P : Packets.System v (single M) h}
variable {N : Fin r → Cylinder} {q : Fin r → ℕ} {S : Fin r → Levels}
  {F : Fin r → Traveling} {z : ℤ × ℤ}

structure Cut (N : Fin r → Cylinder) (S : Fin r → Levels) (h a : ℝ) : Prop where
  inside : |a| < h^8
  gap : ∀ l z, admissible (N l) z.2.natAbs → h^12 < |level (S l) h z - a|

lemma Cut.ne (G : Cut N S h a) (l : Fin r) (hz : admissible (N l) z.2.natAbs) :
    level (S l) h z ≠ a := by
  intro he
  have := G.gap l z hz
  rw [he,sub_self,abs_zero] at this
  exact this.not_ge (by positivity)

lemma ListAt.band (H : ListAt v N S h) (ha : Cut N S h a) (hb : Cut N S h b)
    (hab : a ≤ b) : IsBand v N h a b 12 (amount N S h (Icc a b)) ∧
        amount N S h (Icc a b) ≤ 4*r := by
  have hc := H.count (A := Icc a b) fun c hc => abs_le.mpr
    ⟨(abs_lt.mp ha.inside).1.le.trans hc.1,hc.2.trans (abs_lt.mp hb.inside).2.le⟩
  refine ⟨⟨hab,hc.1,?_⟩,hc.2⟩
  intro x u hu
  obtain ⟨l,z,hz,rfl⟩ := H.covers hu
  rw [show (12:ℝ) = (12:ℕ) by norm_num, Real.rpow_natCast]
  exact ⟨(ha.gap _ _ hz).le,(hb.gap _ _ hz).le⟩

lemma Cut.empty (G : Cut N S h a) : amount N S h (Icc a a) = 0 := by
  apply Finset.sum_eq_zero
  intro l _
  have he : grid (N l) (S l) h (Icc a a) = ∅ :=
    eq_empty_of_forall_notMem fun z hz => G.ne l hz.1 (le_antisymm hz.2.2 hz.2.1)
  rw [he,ncard_empty]

lemma Cut.add (G : Cut N S h b) (H : ListAt v N S h) (hab : a ≤ b) :
    amount N S h (Iio a) + amount N S h (Icc a b) = amount N S h (Iio b) := by
  simp only [amount,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro l _
  have hd : Disjoint (grid (N l) (S l) h (Iio a)) (grid (N l) (S l) h (Icc a b)) :=
    Set.disjoint_left.mpr fun _ hx hy => hy.2.1.not_gt hx.2
  rw [← ncard_union_eq hd ((H.listed l).finite bddAbove_Iio)
    ((H.listed l).finite bddAbove_Icc)]
  congr 1
  ext z
  constructor
  · rintro (hz|hz)
    · exact ⟨hz.1,lt_of_lt_of_le hz.2 hab⟩
    exact ⟨hz.1,hz.2.2.lt_of_ne (G.ne _ hz.1)⟩
  intro hz
  rcases lt_or_ge (level (S l) h z) a with hl|hl
  · exact .inl ⟨hz.1,hl⟩
  exact .inr ⟨hz.1,hl,le_of_lt hz.2⟩

end Corner.ModeRank
