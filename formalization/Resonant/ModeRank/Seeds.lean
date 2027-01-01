module
public import Resonant.ModeRank.Near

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

def seed (h : ℝ) (i : ℕ) := (2+(i:ℝ))*h^10

lemma seed_lower (hh : 0 < h) (i : ℕ) : h^10 < seed h i := by
  unfold seed
  nlinarith [show 0 < h^10 by positivity,show 0 ≤ (i:ℝ)*h^10 by positivity]

lemma seed_upper (hh : 0 < h) (hm : (4*(r:ℝ)+4)*h^2 < 1) (hi : i ≤ 4*r) :
    seed h i + h^12 < h^8 := by
  have h₁ : (i:ℝ) ≤ 4*r := by exact_mod_cast hi
  have h₂ : (4:ℝ)*h^2 < 1 := by nlinarith [show 0 ≤ (r:ℝ)*h^2 by positivity]
  have h₃ : (2+i+h^2)*h^2 < 1 := lt_of_le_of_lt
    (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg h)) hm
  unfold seed
  convert mul_lt_mul_of_pos_right h₃ (show 0 < h^8 by positivity) using 1 <;> ring

lemma separate (hh : 0 < h) (hm : 4*h^2 < 1) (hi : |a-seed h i| ≤ h^12)
    (hj : |a-seed h j| ≤ h^12) : i = j := by
  have hs : ∀ i j : ℕ, i < j → seed h i + 2*h^12 < seed h j := by
    intro i j hij
    have ha : (i:ℝ)+1 ≤ j := by exact_mod_cast hij
    unfold seed
    nlinarith [mul_lt_mul_of_pos_right hm (show 0 < h^10 by positivity),
      mul_le_mul_of_nonneg_right ha (show 0 ≤ h^10 by positivity),
      show 0 < h^10 by positivity]
  rw [abs_le] at hi hj
  rcases lt_trichotomy i j with he|he|he
  · linarith [hs i j he]
  · exact he
  linarith [hs j i he]

abbrev pool (N : Fin r → Cylinder) (S : Fin r → Levels) (h : ℝ) :=
  Σ l, grid (N l) (S l) h (Icc (-(h^8)) (h^8))

def magnitude (y : pool N S h) : ℝ := |level (S y.1) h y.2.val|

lemma ListAt.avoid (H : ListAt v N S h) (hm : (4*(r:ℝ)+4)*h^2 < 1) :
    ∃ i ≤ 4*r, ∀ y : pool N S h, h^12 < |magnitude y - seed h i| := by
  let A := Icc (-(h^8)) (h^8)
  have hs := (H.count (A := A) fun _ ha => abs_le.mpr ha).2
  let (l : Fin r) : Fintype (grid (N l) (S l) h A) :=
    ((H.listed l).finite bddAbove_Icc).fintype
  have ht : Fintype.card (pool N S h) ≤ 4*r := by
    change Fintype.card (Σ l, grid (N l) (S l) h A) ≤ _
    rw [Fintype.card_sigma]
    simpa only [amount,Set.fintypeCard_eq_ncard] using hs
  by_contra! he
  choose f hf using (fun i : Fin (4*r+1) => he i (Nat.le_of_lt_succ i.isLt))
  have hm' : (4:ℝ)*h^2 < 1 := by nlinarith [show 0 ≤ (r:ℝ)*h^2 by positivity]
  have hi : Function.Injective f := by
    intro i j hij
    apply Fin.ext
    exact separate H.small.1 hm' (hf i) (hij.symm ▸ hf j)
  have h₁ := Fintype.card_le_of_injective f hi
  rw [Fintype.card_fin] at h₁
  omega

end Corner.ModeRank
