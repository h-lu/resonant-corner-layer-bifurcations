module
public import Resonant.GauntCalc.Decay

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


lemma scale_large {M d b u e t s P : ℝ} (hM : 0 < M) (hd : 0 < d) (hu : 0 < u)
    (he : 0 < e) (hP : 1 ≤ P) (h₁ : d ≤ P) (h₂ : d ≤ b)
    (h₃ : u ≤ e*e) (hs : s^2 = M*d*u) (ht : t = M*b*e*e*e) :
    s^3 ≤ Real.sqrt M * P * t := by
  have hb := hd.trans_le h₂
  have hp : 0 < P := by linarith
  have hs' : s ≤ Real.sqrt M * P * e := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [hs,mul_pow,mul_pow,Real.sq_sqrt hM.le,sq e]
    exact mul_le_mul (mul_le_mul_of_nonneg_left
      (h₁.trans (by nlinarith : P ≤ P^2)) hM.le) h₃ hu.le (by positivity)
  have h' : s^2 * e ≤ t := by
    rw [hs,ht,show M*b*e*e*e = M*b*(e*e)*e by ring]
    gcongr
  calc
    _ = s * s^2 := by ring
    _ ≤ (Real.sqrt M * P * e) * s^2 := by gcongr
    _ = Real.sqrt M * P * (s^2*e) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h' (mul_nonneg (Real.sqrt_nonneg _) (by linarith))

lemma scale_small {M d b u e t s P : ℝ} (hM : 0 < M) (hd : 0 < d) (hu : 0 < u)
    (he : 0 < e) (h₁ : d ≤ 1) (h₂ : e ≤ 1)
    (h₃ : u ≤ e) (hs : s^2 = M*d*u) (ht : t = M*b*e*e*e)
    (hl : 1 ≤ P*b*e^2) :
    s^3 ≤ Real.sqrt M * P * t := by
  have hs' : s ≤ Real.sqrt M := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg M)
    rw [hs,Real.sq_sqrt hM.le]
    exact (mul_le_of_le_one_right (by positivity) (h₃.trans h₂)).trans
      (mul_le_of_le_one_right hM.le h₁)
  have h' : s^2 ≤ P*t := by
    rw [hs,ht,show P*(M*b*e*e*e) = M * e * (P*b*e^2) by ring]
    apply le_trans _ (le_mul_of_one_le_right (by positivity) hl)
    exact mul_le_mul (mul_le_of_le_one_right hM.le h₁) h₃ hu.le hM.le
  rw [mul_assoc,show s^3=s*s^2 by ring]
  exact mul_le_mul hs' h' (sq_nonneg _) (Real.sqrt_nonneg _)



lemma scale_bound (hN : 3 ≤ N) (hw : w ∈ sphere N) (hi : 1 ≤ i) :
    size w (i+i)^3 ≤ Real.sqrt (mass N) * (2*((↑(i+i)):ℝ))^N * tri w (i+i) (i+i) (i+i) := by
  have hs := size_sq hN hw (i+i)
  rw [← tri_zero,square hN hw] at hs
  have ht := formula hN hw i i i
  unfold closedForm at ht
  have hm := mass_pos (N := N) (by omega)
  rcases le_total 1 (parameter N) with ha|ha
  · have hl : (1:ℝ) ≤ (↑(i+i):ℝ) := by exact_mod_cast (show 1 ≤ i+i by omega)
    apply scale_large hm (total_pos hN _) (weight_pos hN _) (weight_pos hN _)
      (one_le_pow₀ (by linarith)) _ (total_increasing hN ha (by omega))
      (weight_submul hN ha i i) hs ht
    exact (total_bound hN _).trans (by gcongr; linarith)
  · apply scale_small hm (total_pos hN _) (weight_pos hN _) (weight_pos hN _)
      _ _ (weight_decreasing hN ha (by omega)) hs ht (lower_product hN hi)
    · simpa [total] using total_decreasing hN ha (Nat.zero_le (i+i))
    · simpa [weight] using weight_decreasing hN ha (Nat.zero_le i)


end Corner.GauntCalc
