module
public import Resonant.GauntCalc.Formula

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


lemma param_half (hN : 3 ≤ N) : 1/2 ≤ parameter N := by
  have : (3:ℝ) ≤ N := by exact_mod_cast hN
  unfold parameter
  linarith

lemma total_step_bound (hN : 3 ≤ N) (n : ℕ) :
    (n+2*parameter N)/(n+1+parameter N) ≤ (((n:ℝ)+2)/(n+1))^N := by
  have ha := param_pos hN
  rw [show ((n:ℝ)+2)/(n+1) = 1 + 1/(n+1) by field_simp; ring]
  apply le_trans _ (one_add_mul_le_pow (by linarith [show 0 < (1:ℝ)/(n+1) by positivity]) N)
  rw [show (n+2*parameter N)/(n+1+parameter N) = 1 + (parameter N-1)/(n+1+parameter N) by
    field_simp; ring, ← mul_div_assoc, mul_one]
  apply add_le_add_right
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ (N:ℝ)*(n+1) := by
      have : parameter N - 1 ≤ N := by unfold parameter; linarith [Nat.cast_nonneg (α := ℝ) N]
      gcongr
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)

lemma total_bound (hN : 3 ≤ N) (n : ℕ) : total N n ≤ (n+1:ℝ)^N := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [total,Nat.cast_succ,show (n:ℝ)+1+1=n+2 by ring]
    have ha := total_pos hN n
    have ht := param_pos hN
    apply (mul_le_mul (total_step_bound hN n) ih ha.le (by positivity)).trans
    rw [← mul_pow,div_mul_cancel₀ _ (by positivity)]

lemma total_increasing (hN : 3 ≤ N) (ha : 1 ≤ parameter N) :
    Monotone (total N) := by
  apply monotone_nat_of_le_succ
  intro n
  have hp := param_pos hN
  rw [total.eq_2]
  exact le_mul_of_one_le_left (total_pos hN n).le ((one_le_div (by positivity)).2 (by linarith))

lemma weight_submul (hN : 3 ≤ N) (ha : 1 ≤ parameter N) (i j : ℕ) :
    weight N (i+j) ≤ weight N i * weight N j := by
  induction j with
  | zero => simp [weight]
  | succ j ih =>
    rw [← Nat.add_assoc,weight.eq_2 N (i+j),Nat.cast_add,weight.eq_2 N j,mul_left_comm (weight N i)]
    have hp := param_pos hN
    refine mul_le_mul ?_ ih (weight_pos hN (i+j)).le (by positivity)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) i) (sub_nonneg.mpr ha)]


end Corner.GauntCalc
