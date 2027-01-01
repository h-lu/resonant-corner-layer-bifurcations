module
public import Resonant.MeanSpec.Low

@[expose] public noncomputable section
namespace Corner.MeanSpec
open Set Filter Topology Metric MeasureTheory TopologicalSpace Physical Outside
open Nonlinear Folds Reduce Away Locality MeanZoom
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 440000
variable {N : ℕ} {d : Data N} {B : Base N} {x y z : E N}
  {D Ω T : Set (E N)} {S : Set (Field N)} {U V : Family N}
  {v : Normal} {u w f g φ ψ p q : Field N} {i j k n : ℕ} {a b c h r s t L K : ℝ}
  {ι : Type} {R : Regime ι} {α β : ι → ℝ} {Y W F G P Q : ι → Field N}
  {Λ : Refs N} {A : Corner.Jets N} {δ : Line} {I : ι → ℕ}
lemma virial (J : Sheet v d S D Λ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ p ∈ S, Virial.Regular (d.mean p) (baseR d D Λ p) h := by
  filter_upwards [J.regular,self_mem_nhdsWithin] with h hs hh p hp x hx
  have hr := ((J.geom hp).mean_smooth _ hx).comp (f := Prod.snd) (h,x) contDiffAt_snd
  exact ((contDiffAt_const.mul (((hs _ hp).2 _ hx).sub hr)).div contDiffAt_fst
    (show 0 < h from hh).ne').of_le (by simp)

def Reads (v : Normal) (d : Data N) (S : Set (Field N)) (D : Set (E N)) (Λ : Refs N)
    (A : Corner.Jets N) :=
  (∀ p ∈ S, Expansion v (d.mean p) D (baseR d D Λ p) (A (d.mean p) D)) ∧
    ∃ Y, UniformExpansion (data d S) Y Λ A

lemma reads (J : Sheet v d S D Λ) : ∃ A, Reads v d S D Λ A := by
  obtain ⟨Y,A,_,_,_,h⟩ := J.bounds
  exact ⟨A,fun p hp => (h.1.2.1 _ ⟨p,hp,rfl⟩ D J.label).2.1,Y,h.2.2.2.2.2.1⟩

lemma error_rate (J : Sheet v d S D Λ) (hA : Reads v d S D Λ A) (n i k : ℕ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ p ∈ S, ∀ y ∈ d.surface, ∀ s, |h*s| ≤ Real.sqrt h →
      |iteratedDeriv k (fun u => logD i (fun a => jetError (d.mean p) (baseR d D Λ p) (A (d.mean p) D) (2*(n+1)) a y u) h) s| ≤ h^n := by
  obtain ⟨_,hu⟩ := hA.2
  obtain ⟨C,hC,hb⟩ := hu (2*(n+1)) i 0 k
  have ht : Tendsto (fun h : ℝ => C * 2^(n+1+1) * h) (𝓝[>] 0) (𝓝 0) :=
    by simpa using (continuousAt_id (x := (0:ℝ))).continuousWithinAt (s := Ioi 0)
      |>.const_mul (C * 2^(n+1+1)) |>.tendsto
  filter_upwards [hb,ht.eventually (Iic_mem_nhds zero_lt_one),Ioo_mem_nhdsGT one_pos]
    with h he ha hh p hp' y hy s hs
  have hp : 0 < h := hh.1
  have hx := (he _ ⟨p,hp',rfl⟩ D J.label y hy s hs).2.1
  simp only [covNorm,cov,Finset.univ_unique,Finset.sum_singleton,Real.sqrt_sq_eq_abs] at hx
  refine hx.trans ?_
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left (order_rate hp hh.2.le hs _) hC.le).trans ?_
  rw [pow_succ]
  exact (show C * (h^n*h*2^(n+1+1)) = C*2^(n+1+1)*h * h^n by ring).trans_le
    (mul_le_of_le_one_left (pow_nonneg hp.le _) ha)

lemma adjusted_bound (J : Sheet v d S D Λ) (hA : Reads v d S D Λ A) (n : ℕ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ p ∈ S, ∀ y ∈ d.surface, ∀ s, |h*s| ≤ Real.sqrt h →
      |jetError (d.mean p) (baseR d D Λ p) (A (d.mean p) D) (2*(n+2)) h y s| ≤ h^n ∧
      |Locality.adjusted (d.mean p) (baseR d D Λ p) (A (d.mean p) D) (2*(n+2)) h y s| ≤ 2*h^n := by
  filter_upwards [error_rate J hA (n+1) 0 0,error_rate J hA (n+1) 1 0,
    error_rate J hA (n+1) 0 1,Ioo_mem_nhdsGT one_pos] with h hz ha hb hp p hpi y hy s hs
  have h₀ := hz _ hpi _ hy _ hs
  have h₁ := ha _ hpi _ hy _ hs
  have h₂ := hb _ hpi _ hy _ hs
  simp only [logD,iteratedDeriv_zero,Real.exp_zero,mul_one,iteratedDeriv_one] at h₀ h₁ h₂
  have hi := hp.1
  have hh := pow_le_pow_of_le_one hi.le hp.2.le (Nat.le_succ n)
  refine ⟨h₀.trans hh,?_⟩
  unfold Locality.adjusted logD
  rw [iteratedDeriv_one,two_mul (h^n)]
  refine (abs_sub ..).trans (add_le_add (h₁.trans hh) ?_)
  rw [abs_mul]
  exact (mul_le_mul (sqrt_bound hi hp.2.le hs).2 h₂ (abs_nonneg _) (by positivity)).trans_eq
    (by rw [pow_succ',inv_mul_cancel_left₀ hi.ne'])



end Corner.MeanSpec
