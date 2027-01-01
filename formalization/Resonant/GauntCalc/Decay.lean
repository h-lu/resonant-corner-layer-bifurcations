module
public import Resonant.GauntCalc.Growth

@[expose] public noncomputable section
namespace Corner.GauntCalc
open Set Filter Topology Metric MeasureTheory
open scoped Classical ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 300000
variable {N l k n : ℕ} {v : Normal} {d e : Data N} {x y z : E N} {p q : Field N}
  {U R V : Family N} {a b c h r s t L A I : ℝ} {χ : Line} {H : ℕ → ℝ}
open Harmonic ShellPolar
variable {w : E N} {m i j : ℕ} {F G : Field N}


lemma weight_decreasing (hN : 3 ≤ N) (ha : parameter N ≤ 1) : Antitone (weight N) := by
  apply antitone_nat_of_succ_le
  intro n
  rw [weight.eq_2]
  exact mul_le_of_le_one_left (weight_pos hN n).le ((div_le_one (by positivity)).2 (by linarith))

lemma total_decreasing (hN : 3 ≤ N) (ha : parameter N ≤ 1) : Antitone (total N) := by
  apply antitone_nat_of_succ_le
  intro n
  have hp := param_pos hN
  rw [total.eq_2]
  exact mul_le_of_le_one_left (total_pos hN n).le ((div_le_one (by positivity)).2 (by linarith))

lemma weight_lower (hN : 3 ≤ N) (n : ℕ) : 1 ≤ (n+1:ℝ) * weight N n := by
  induction n with
  | zero => simp [weight]
  | succ n ih =>
    have ha := param_half hN
    rw [weight.eq_2,Nat.cast_succ,← mul_assoc]
    apply ih.trans
    apply mul_le_mul_of_nonneg_right _ (weight_pos hN n).le
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (param_pos hN).le]

lemma total_lower (hN : 3 ≤ N) (n : ℕ) : 1 ≤ (n+1:ℝ) * total N n := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    have ha := param_half hN
    have hp := param_pos hN
    rw [total.eq_2,Nat.cast_succ,← mul_assoc]
    apply ih.trans
    apply mul_le_mul_of_nonneg_right _ (total_pos hN n).le
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hp.le]

lemma lower_product (hN : 3 ≤ N) (hi : 1 ≤ i) :
    1 ≤ (2*((↑(i+i)):ℝ))^N * total N (i+i+i) * (weight N i)^2 := by
  have h : (1:ℝ) ≤ i := by exact_mod_cast hi
  have h₁ := weight_lower hN i
  have h₂ := total_lower hN (i+i+i)
  have h₃ : (((↑(i+i+i)):ℝ)+1)*(i+1)^2 ≤ (2*((↑(i+i)):ℝ))^N := by
    push_cast
    apply le_trans _ (pow_le_pow_right₀ (by linarith) hN)
    rw [show (3:ℕ) = 1 + 2 from rfl,pow_add,pow_one]
    exact mul_le_mul (by linarith) (by gcongr; linarith) (by positivity) (by positivity)
  have := total_pos hN (i+i+i)
  calc
    _ ≤ (((↑(i+i+i)):ℝ)+1) * total N (i+i+i) * ((i+1:ℝ) * weight N i)^2 :=
      one_le_mul_of_one_le_of_one_le h₂ (one_le_pow₀ h₁)
    _ = ((((↑(i+i+i)):ℝ)+1)*(i+1)^2) * total N (i+i+i) * (weight N i)^2 := by ring
    _ ≤ _ := by gcongr


end Corner.GauntCalc
