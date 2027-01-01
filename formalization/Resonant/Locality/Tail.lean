module
public import Resonant.Locality.Match

@[expose] public noncomputable section
namespace Corner.Locality
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
open scoped ContDiff
open MeasureTheory TopologicalSpace Physical Outside Zoom
open scoped RealInnerProductSpace
variable {N : ℕ} {d e : Data N} {x y z : E N} {D Ω : Set (E N)} {U V : Family N}
  {v : Normal} {u w f g : Field N} {A B : Coeff N} {i j k n : ℕ} {a b c h r s t : ℝ}
  {ι : Type} {l : Filter ι}

lemma sqrt_bound (hp : 0 < h) (hh : h ≤ 1) (ht : |h*s| ≤ Real.sqrt h) :
    h*(1+s^2) ≤ 2 ∧ |s| ≤ h⁻¹ := by
  have h₁ := (Real.le_sqrt (abs_nonneg _) hp.le).mp ht
  rw [sq_abs,mul_pow,pow_two h,mul_assoc] at h₁
  have h₂ := (mul_le_mul_iff_right₀ hp).mp (h₁.trans_eq (mul_one _).symm)
  refine ⟨by linarith,?_⟩
  rw [← one_div,le_div_iff₀ hp,mul_comm,← abs_of_pos hp,← abs_mul]
  exact ht.trans (Real.sqrt_le_one.mpr hh)

lemma order_rate (hp : 0 < h) (hh : h ≤ 1) (ht : |h*s| ≤ Real.sqrt h) (n : ℕ) :
    h^(2*n+1) * (Real.sqrt (1+s^2))^(2*n+2) ≤ h^n * 2^(n+1) := by
  have h₁ : 0 ≤ 1+s^2 := by positivity
  have he := pow_le_pow_left₀ (mul_nonneg hp.le h₁) (sqrt_bound hp hh ht).1 (n+1)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (pow_nonneg hp.le _))
  rw [show 2*n+2 = 2*(n+1) by omega,pow_mul,Real.sq_sqrt h₁,mul_pow,← mul_assoc,
    ← pow_add,show n+(n+1) = 2*n+1 by omega]

lemma error_rate (hA : Expansion v d D U A) (n i k : ℕ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ y ∈ d.surface, ∀ s, |h*s| ≤ Real.sqrt h →
      |iteratedDeriv k (fun u => logD i (fun a => jetError d U A (2*(n+1)) a y u) h) s| ≤ h^n := by
  obtain ⟨C,hC,hb⟩ := hA.2.2.2 (2*(n+1)) i 0 k
  have ht : Tendsto (fun h : ℝ => C * 2^(n+1+1) * h) (𝓝[>] 0) (𝓝 0) :=
    by simpa using (continuousAt_id (x := (0:ℝ))).continuousWithinAt (s := Ioi 0)
      |>.const_mul (C * 2^(n+1+1)) |>.tendsto
  filter_upwards [hb,ht.eventually (Iic_mem_nhds zero_lt_one),Ioo_mem_nhdsGT one_pos]
    with h he ha hh y hy s hs
  have hp : 0 < h := hh.1
  have hx := he y hy s hs
  simp only [covNorm,cov,Finset.univ_unique,Finset.sum_singleton,Real.sqrt_sq_eq_abs] at hx
  refine hx.trans ?_
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left (order_rate hp hh.2.le hs _) hC.le).trans ?_
  rw [pow_succ]
  exact (show C * (h^n*h*2^(n+1+1)) = C*2^(n+1+1)*h * h^n by ring).trans_le
    (mul_le_of_le_one_left (pow_nonneg hp.le _) ha)
end Corner.Locality
