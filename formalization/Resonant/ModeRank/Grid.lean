module
public import Resonant.ModeRank.Sum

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

def number (l : ℤ) := modeIndex l.natAbs (decide (0 < l)) - 1

lemma number_index (l : ℤ) :
    number l + 1 = modeIndex l.natAbs (decide (0 < l)) :=
  Nat.sub_add_cancel (Azimuth.index_pos _ _)

lemma number_bij : Function.Bijective number := by
  constructor
  · intro l j hj
    simp only [number,modeIndex, decide_eq_true_eq] at hj
    split_ifs at hj <;> omega
  intro i
  obtain ⟨n,s,hs⟩ := Azimuth.occurrence i
  refine ⟨if s then (n:ℤ) else -(n:ℤ),?_⟩
  cases s <;> simp [number,modeIndex] at * <;> split_ifs at * <;> omega

def level (L : Levels) (h : ℝ) (z : ℤ × ℤ) :=
  L h z.1.natAbs z.2.natAbs (decide (0 < z.1))

def grid (M : Cylinder) (L : Levels) (h : ℝ) (A : Set ℝ) :=
  {z : ℤ × ℤ | admissible M z.2.natAbs ∧ level L h z ∈ A}

structure Listed (v : Normal) (M : Cylinder) (L : Levels) (h : ℝ) : Prop where
  pos : 0 < h
  spec : Nonempty (Azimuth.Spectrum v M h)
  exact : Azimuth.Exact v M L h

lemma Listed.formula (H : Listed v M L h) (D : Azimuth.Spectrum v M h) (z : ℤ × ℤ) :
    level L h z = D.val (number z.1) + (h*z.2.natAbs)^2 := by
  have hh := D.ordered z.2.natAbs (number z.1)
  rw [number_index] at hh
  exact Azimuth.unique (H.exact.ordered _ _ _) hh

lemma signs (m : ℕ) : {l : ℤ | l.natAbs = m}.ncard = weight m := by
  have hh : {l : ℤ | l.natAbs = m} = {(m:ℤ),-(m:ℤ)} := by
    ext l; simp only [mem_ofPred_eq,mem_insert_iff,mem_singleton_iff]; omega
  rw [hh]
  by_cases hm : m = 0
  · simp [weight, hm]
  simp [weight,hm, show (m:ℤ) ≠ -(m:ℤ) by omega]

lemma Listed.rank (H : Listed v M L h) (P : Packets.System v (single M) h)
    (hs : Slice v M h m) (ha : ∀ a ∈ A, |a| ≤ h^8) (hb : BddAbove A) :
    finrank ℝ (band v (single M) h A) = (grid M L h A).ncard := by
  obtain ⟨D⟩ := H.spec
  let J := (fun i => D.val i + (h*m)^2) ⁻¹' A
  have he : grid M L h A = (number ⁻¹' J) ×ˢ {l : ℤ | l.natAbs = m} := by
    ext z
    simp only [grid,mem_ofPred_eq,mem_prod,mem_preimage,J,H.formula D]
    constructor
    · rintro ⟨hm,hz⟩
      obtain ⟨f,hf⟩ := (D.ordered z.2.natAbs (number z.1)).1
      have hj := hs.only _ hm _ (ha _ hz) f hf
      exact ⟨hj ▸ hz, hj⟩
    rintro ⟨hz,hj⟩
    rw [hj]
    exact ⟨hs.allowed,hz⟩
  rw [he,ncard_prod,signs,ncard_preimage_of_injective_subset_range number_bij.1
    (by rw [number_bij.2.range_eq]; exact subset_univ _),mul_comm]
  exact ModeRank.rank P hs ha hb (D.count _ A hb)

def rect (l : ℤ) (m : ℕ) :=
  (number ⁻¹' Iio (number l)) ×ˢ Icc (-(m:ℤ)) (m:ℤ)

lemma compact_rect (l : ℤ) (m : ℕ) : (rect l m).Finite :=
  ((finite_Iio _).preimage number_bij.1.injOn).prod (finite_Icc _ _)

lemma Listed.tail (H : Listed v M L h) (t : ℝ) :
    ∃ l : ℤ, ∃ m : ℕ, t < level L h (l,0) ∧ t < level L h (0,m) := by
  obtain ⟨D⟩ := H.spec
  obtain ⟨i,hi⟩ := (D.high.eventually (eventually_gt_atTop t)).exists
  obtain ⟨l,hl⟩ := number_bij.2 i
  obtain ⟨m,hm⟩ := exists_nat_gt ((|t - D.val 0|+1)/h)
  refine ⟨l,m,?_,?_⟩
  · simpa [H.formula D,hl] using hi
  rw [H.formula D]
  simp only [Int.natAbs_natCast, show number 0 = 0 by simp [number,modeIndex]]
  have h₁ := (div_lt_iff₀ H.pos).mp hm
  have h₂ := le_abs_self (t - D.val 0)
  nlinarith [sq_nonneg (h*m - 1),abs_nonneg (t-D.val 0)]

lemma Listed.outside (H : Listed v M L h) {z : ℤ × ℤ}
    (hl : t < level L h (l,0)) (hm : t < level L h (0,m)) (hz : z ∉ rect l m) :
    t < level L h z := by
  obtain ⟨D⟩ := H.spec
  simp only [H.formula D,Int.natAbs_zero,Nat.cast_zero,mul_zero,
    show number 0 = 0 by simp [number,modeIndex], Int.natAbs_natCast] at *
  by_cases hi : number l ≤ number z.1
  · exact hl.trans_le (add_le_add (D.mono hi) (by simpa using sq_nonneg (h*z.2.natAbs)))
  have hj : m ≤ z.2.natAbs := by
    by_contra! he
    exact hz ⟨not_le.mp hi,by exact ⟨by omega,by omega⟩⟩
  exact hm.trans_le (add_le_add (D.mono (Nat.zero_le _)) (pow_le_pow_left₀
    (mul_nonneg H.pos.le (Nat.cast_nonneg m)) (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr hj) H.pos.le) 2))

lemma Listed.finite (H : Listed v M L h) (hb : BddAbove A) : (grid M L h A).Finite := by
  obtain ⟨t,ht⟩ := hb
  obtain ⟨l,m,hl,hm⟩ := H.tail t
  apply (compact_rect l m).subset
  intro z hz
  exact by_contra fun hn => (H.outside hl hm hn).not_ge (ht hz.2)

end Corner.ModeRank
