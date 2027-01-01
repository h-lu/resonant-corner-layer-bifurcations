module
public import Resonant.Branches.Centers
public import Resonant.Mixed.Curved

@[expose] public noncomputable section
namespace Corner.Turning
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
open scoped ContDiff
variable {f g : Line} {r d e c a b l u x y t : ℝ}


open Isolate Away RankOne
variable {H : ℕ → ℝ} {m : ℕ → Line} {h p : ℝ}

def Tiny (f : Line) (r c : ℝ) :=
  |f 0| ≤ c^2/32*r^2 ∧ |deriv f 0| ≤ c^2/32*r

lemma tiny (hh : Down H) (hc : 0 < c) (h₀ : SeqFlat H (fun i => m i 0))
    (h₁ : SeqFlat H (fun i => deriv (m i) 0)) (p : ℝ) :
    ∀ᶠ i in atTop, Tiny (m i) (H i ^ p) c := by
  have hpos : 0 < c^2/32 := by positivity
  have he := Isolate.small (at_center hh h₀) (p*2) hpos
  have hd := Isolate.small (at_center hh h₁) p hpos
  obtain ⟨q,hq⟩ := (short_iff.mp (he.and hd)).exists
  filter_upwards [hq] with i hi
  have ht := hi 0 (abs_zero.le.trans (Real.rpow_nonneg (hh.1 i).le _))
  rw [Tiny,← Real.rpow_mul_natCast (hh.1 i).le]
  norm_num
  exact ⟨ht.1.le,ht.2.le⟩

lemma Tiny.shape (ht : Tiny f r c) (hc : 0 < c) (h : Arc f r d e) (hl : c ≤ d) :
    Shape f r d e := by
  have h₀ := div_le_div_of_nonneg_right (pow_le_pow_left₀ hc.le hl 2)
    (show (0:ℝ) ≤ 32 by norm_num)
  exact h.shape (ht.1.trans (mul_le_mul_of_nonneg_right h₀ (sq_nonneg r)))
    (ht.2.trans (mul_le_mul_of_nonneg_right h₀ h.pos.le))

structure Size (h c : ℝ) : Prop where
  pos : 0 < h
  small : h ≤ 1
  speed : 0 < c
  width : 4*h ≤ c^2

lemma size (hh : Down H) (hc : 0 < c) : ∀ᶠ i in atTop, Size (H i) c := by
  filter_upwards [hh.2.2.eventually (Iic_mem_nhds zero_lt_one),
    hh.2.2.eventually (Iic_mem_nhds (show 0 < c^2/4 by positivity))] with i hi h
  exact ⟨hh.1 i,hi,hc,by linarith only [show H i ≤ c^2/4 from h]⟩

lemma Size.accuracy (hs : Size h c) : h^(2:ℝ) ≤ h := by
  rw [Real.rpow_two]
  exact pow_le_of_le_one hs.pos.le hs.small (by decide : (2:ℕ) ≠ 0)

lemma Size.controls (hs : Size h c) (hl : c ≤ d) : h^(2:ℝ) ≤ d^2/4 ∧ 4*h^(2:ℝ) ≤ h*d^2 := by
  have he := hs.width.trans (pow_le_pow_left₀ hs.speed.le hl 2)
  refine ⟨hs.accuracy.trans (by linarith only [he]),?_⟩
  rw [Real.rpow_two]
  linarith only [mul_le_mul_of_nonneg_left he hs.pos.le]
end Corner.Turning
