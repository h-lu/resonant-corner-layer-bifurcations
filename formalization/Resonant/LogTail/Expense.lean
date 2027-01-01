module
public import Resonant.LogTail.Peak

@[expose] public noncomputable section
namespace Corner.LogTail
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 450000
open Physical Nonlinear Folds Reduce Cluster Away Isolate Locality
variable {N k n m : ℕ} {B : Base N} {d : Data N} {D : Set (E N)} {x y : E N}
    {f g u w φ : Field N} {U : Family N} {v : Normal} {β : Weight B}
    {a b c h r t s A C K L ε : ℝ} {ι : Type} {R : Regime ι}
    {Y : ι → Field N} {V : ι → X B} {ℓ : ι → ℝ}

lemma quadratic (hf : Neutral d f) (hd : Geometry d) :
    ∃ A > 0, ∀ x ∈ d.closed, ∀ k : ℕ, 0 < k → expense f k x ≤ A * k ^ 2 := by
  obtain ⟨L,hL⟩ := hd.compact.exists_bound_of_continuousOn (expense_cont hf.smooth 1).continuousOn
  obtain ⟨M,hM⟩ := hd.compact.exists_bound_of_continuousOn (expense_cont hf.smooth 2).continuousOn
  refine ⟨|L|+|M|+1,by positivity,fun x hx k hk => ?_⟩
  have h₁ : |expense f 1 x| ≤ |L| := (Real.norm_eq_abs _).symm.le.trans ((hL x hx).trans (le_abs_self _))
  have h₂ : |expense f 2 x| ≤ |M| := (Real.norm_eq_abs _).symm.le.trans ((hM x hx).trans (le_abs_self _))
  have h₃ : (1:ℝ) ≤ k := by exact_mod_cast hk
  have he : expense f k x = (k:ℝ)*(2-k)*expense f 1 x + ((k:ℝ)*(k-1)/2)*expense f 2 x := by
    unfold expense
    push_cast
    ring
  rw [he]
  refine le_trans (le_abs_self _) ((abs_add_le ..).trans ?_)
  rw [abs_mul,abs_mul (_ / 2)]
  have hs : |(k:ℝ)*(2-k)| ≤ (k:ℝ)^2 :=
    abs_le.mpr ⟨by nlinarith,by nlinarith⟩
  have ht : |(k:ℝ)*(k-1)/2| ≤ (k:ℝ)^2 := abs_le.mpr ⟨by nlinarith,by nlinarith⟩
  refine (add_le_add (mul_le_mul hs h₁ (abs_nonneg _) (sq_nonneg _))
    (mul_le_mul ht h₂ (abs_nonneg _) (sq_nonneg _))).trans ?_
  nlinarith [sq_nonneg (k:ℝ)]

lemma weighted_bound (hf : Neutral B.d f) (ha : 0 < a) (hl : L * ‖β.density‖ ≤ a)
    (c : ℝ) :
    ∃ C > 0, ∀ h, Crossing.At B U h →
      (∀ x ∈ B.d.closed, Z B.d U h x ≤ 2*a → |f x| ≤ c*h) →
      ∀ b, |b| ≤ L → ∀ u, WMode B.d U β.field (density N) h b u →
      ∀ s ≥ 0, SupLE B.d u s → ∀ x ∈ B.d.closed, ∀ k : ℕ, 0 < k →
        |f x|^k * |u x| ≤ (C*k*h)^k * s := by
  obtain ⟨A,hA,hq⟩ := quadratic hf B.ok
  let C := |c| + Real.sqrt (A/a)
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  intro h ht hz b hb u hm s hs hu x hx k hk
  have hh := ht.pos
  obtain ⟨y,hy,hp⟩ := B.ok.compact.exists_isMaxOn ⟨x,hx⟩
    (classical_cont ((hf.power k).times hm.1)).abs
  rw [← abs_pow,← abs_mul,← Pi.pow_apply,← Pi.mul_apply]
  refine le_trans (show _ ≤ |(f^k*u) y| from hp hx) ?_
  by_cases hn : (f^k*u) y = 0
  · rw [hn,abs_zero]; positivity
  have hi : |f y| ≤ C*k*h := by
    rcases le_or_gt (Z B.d U h y) (2*a) with hc|hc
    · have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
      exact (hz _ hy hc).trans (mul_le_mul_of_nonneg_right
        ((le_abs_self c).trans ((le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans
          (le_mul_of_one_le_right hC.le hk'))) hh.le)
    have he := peak hf ht hm hy hn (fun _ h => hp h)
    have ht := (mul_le_mul_of_nonneg_left (coercive hl hb hy hc.le) (sq_nonneg _)).trans
      (he.trans (mul_le_mul_of_nonneg_left (hq y hy k hk) (sq_nonneg _)))
    have h₀ : |f y| ≤ Real.sqrt (A/a)*k*h := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [sq_abs,mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
      field_simp
      linarith
    exact h₀.trans (by unfold C; gcongr; exact le_add_of_nonneg_left (abs_nonneg _))
  rw [Pi.mul_apply,Pi.pow_apply,abs_mul,abs_pow]
  exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hi _) (hu _ hy) (abs_nonneg _) (by positivity)

end Corner.LogTail
