module
public import Resonant.SlowScale.Dichotomy

@[expose] public noncomputable section
namespace Corner.SlowScale
open Set Filter Topology MeasureTheory Metric
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 450000
open MovingJet RadialJet BlockSpeed
variable {k n m j l : ℕ} {x y u w : E k} {Φ Ψ : E k → ℝ} {F G Q : E k → E k}
    {a b c d s t r A B C H ε δ η ρ p : ℝ} {J K : E k →L[ℝ] E k} {tor : Bool}
open Away Isolate
variable {ι κ : Type} {R : Regime ι} {S : Regime κ} {f g q : ι → ℝ}
  {v₀ : ι → E k} {b₀ : Bool} {i₀ : κ → ι}

lemma product (hd : Decides R) (h : Cost R true (fun i => f i * g i)) :
    Cost R true f ∨ Cost R true g := by
  rcases dichotomy hd f with hf|⟨hp,hi⟩
  · exact Or.inl hf
  refine Or.inr ((h.mul hi).congr ?_)
  filter_upwards [hp] with i hh
  rw [mul_comm (f i),mul_assoc,mul_inv_cancel₀ hh,mul_one]

lemma cancel (h : Cost R true (fun i => f i * g i)) (hi : Cost R false (fun i => (g i)⁻¹))
    (hp : ∀ᶠ i in R.l, g i ≠ 0) : Cost R true f := by
  refine (h.mul hi).congr ?_
  filter_upwards [hp] with i hh
  rw [mul_assoc,mul_inv_cancel₀ hh,mul_one]

lemma square_root (hf : Cost R true (fun i => f i ^ 2)) : Cost R true f := by
  intro K
  filter_upwards [hf (K * 2),R.pos] with i hi hh
  apply le_of_sq_le_sq _ (by positivity)
  simpa only [Real.rpow_mul hh.le,Real.rpow_two,norm_pow] using hi

lemma small_diff (hf : Cost R true (fun i => f i ^ 2 - g i ^ 2))
    (hp : ∀ᶠ i in R.l, 0 ≤ f i ∧ 0 ≤ g i) : Cost R true (fun i => f i - g i) := by
  apply square_root
  apply Cost.of_le hf
  filter_upwards [hp] with i hi
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  rcases le_total (f i) (g i) with h|h
  · nlinarith [neg_le_abs (f i^2-g i^2),mul_le_mul_of_nonneg_left h hi.1]
  · nlinarith [le_abs_self (f i^2-g i^2),mul_le_mul_of_nonneg_left h hi.2]

lemma flat_sign (hf : Cost R true (fun i => f i + g i))
    (hu : Cost R false (fun i => |f i|⁻¹)) (hp : ∀ᶠ i in R.l, f i ≠ 0) :
    ∀ᶠ i in R.l, f i * g i < 0 := by
  filter_upwards [small_lt hf hu (hp.mono fun _ h => abs_pos.mpr h),hp] with i hi hh
  rcases lt_or_gt_of_ne hh with h|h
  · rw [abs_of_neg h,abs_lt] at hi
    exact mul_neg_of_neg_of_pos h (by linarith [hi.1])
  rw [abs_of_pos h,abs_lt] at hi
  exact mul_neg_of_pos_of_neg h (by linarith [hi.2])

end Corner.SlowScale
