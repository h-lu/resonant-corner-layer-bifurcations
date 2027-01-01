module
public import Resonant.PulseMatch.Setting

@[expose] public noncomputable section
namespace Corner.PulseMatch
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 460000
open Physical Nonlinear Folds Reduce Crossing Away Isolate RankOne
open Locality
variable {ι : Type} {R : Regime ι} {i j k n : ℕ}
  {N : ℕ} {B : Base N} {d : Data N} {D : Set (E N)} {U V F G : Family N}
  {φ ψ f g : Field N} {z w q u : X B} {v : Normal}
  {a b c r t s' h κ γ L K ε η : ℝ} {x y : E N}
  {I : ι → ℕ} {α β : ι → ℝ} {Φ Ψ : ι → Field N} {Y W : ι → Family N}
  {H ν : ℕ → ℝ} {J : ℕ → ℕ} {Ψ₀ : ℕ → Field N}
open RingGap Annulus FiniteMean
variable {A₀ W₀ : Past N} {p : Pulses N} {r₀ r₁ : Controls}
  {P : Controls → Field N} {C : Controls → Family N} {Y₀ : Set (Field N)} {m : ℕ} {d₀ J₂ ρ : ℝ}
open Directional Corner.Complement
variable {Ξ : ℕ → Controls → ScalarChart N} {χ : RealChart N} {T pwr : ℝ}
  {μ : Line} {Z₁ X₁ : ℝ → X B} {G₁ : ℝ → Field N}
open PulseLine
variable {τ : ι → ℝ} {e z₀ : ι → X B} {f₀ : ι → RealPath N}
  {δ : ι → ℝ} {u₁ : ι → Controls}
open Mixed
variable {R₀ : Regime ι} {P₁ P₂ : ι → ℝ → X B} {Λ : ι → Line}
variable {hh : Down p.H}
open PulseCoeff Up
variable {O : Opens (ℝ × ℝ)} {E₀ : ℝ × ℝ → Field N} {Z₀ : ℝ × ℝ → X B}
  {l : ℕ} {j₀ : ControlLine} {σ : ι → ℝ} {π₀ : ι → ControlLine}
variable (q₀ : PulseCoeff.Selected B v D U V γ ρ Y₀ p a d₀ J₂ A₀ W₀ J)
variable {R₁ : Refs N} {W₁ : Jets N} {χ₁ χ₂ : Line} {b₀ : ℝ} {S : Set (Data N)}
  {r₂ : Controls} {M : Coeff N} {h₀ : ℝ}

open Control
variable (c₀ : Setting v d p R₁ W₁)


lemma read {G : Data N → Field N} {K : Set (E N)}
    (ht : Terms p) (hx : x ∈ K)
    (h : ∀ r, Box r → AlongField (p.dataAt d r) (directions p d) K G
      (fun f => |f x|) a) :
    Bound (fun r => G (p.dataAt d r) x) a := by
  intro r hr
  refine ⟨by simpa only [Real.norm_eq_abs] using (h r hr).2.1,fun u hu => ?_⟩
  obtain ⟨f,hf,he⟩ := (h r hr).2.2 _ ⟨u,hu,rfl⟩
  exact ⟨f x,(hf.2.1.1 x hx).congr_of_eventuallyEq
    (.of_forall fun t => by dsimp only; rw [ht.line d hr hu]),by rwa [Real.norm_eq_abs]⟩

include c₀

lemma inner_error (ht : Terms p) (hl : Label d D) (l : ℕ) :
    ∃ C > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ y ∈ d.surface, ∀ s, |h*s| ≤ Real.sqrt h →
      Bound (fun r => jetError (p.dataAt d r) (R₁ (p.dataAt d r) D)
        (W₁ (p.dataAt d r) D) l h y s) (C*h^(l+1)*(Real.sqrt (1+s^2))^(l+2)) := by
  obtain ⟨C,hC,hb⟩ := c₀.errors l 0 0 0
  refine ⟨C,hC,?_⟩
  filter_upwards [hb] with h he y hy s hs
  apply read (G := fun e z => jetError e (R₁ e D) (W₁ e D) l h z s) ht hy
  intro r hr
  have hx := he _ (subset_wide p d ⟨r,hr,rfl⟩) _ hl y hy s hs
  simp only [covNorm,cov,Finset.univ_unique,Finset.sum_singleton,Real.sqrt_sq_eq_abs,
    iteratedDeriv_zero,logD,Real.exp_zero,mul_one] at hx
  exact hx

lemma error_bound (ht : Terms p) (hl : Label d D) (n : ℕ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ y ∈ d.surface, ∀ s, |h*s| ≤ Real.sqrt h →
      Bound (fun r => jetError (p.dataAt d r) (R₁ (p.dataAt d r) D)
        (W₁ (p.dataAt d r) D) (2*(n+1)) h y s) (h^n) := by
  obtain ⟨C,hC,hb⟩ := inner_error c₀ ht hl (2*(n+1))
  have ht : Tendsto (fun h : ℝ => C * 2^(n+1+1) * h) (𝓝[>] 0) (𝓝 0) :=
    by simpa using (continuousAt_id (x := (0:ℝ))).continuousWithinAt (s := Ioi 0)
      |>.const_mul (C * 2^(n+1+1)) |>.tendsto
  filter_upwards [hb,ht.eventually (Iic_mem_nhds zero_lt_one),Ioo_mem_nhdsGT one_pos]
    with h he ha hh y hy s hs
  have hp : 0 < h := hh.1
  apply (he y hy s hs).mono
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left (order_rate hp hh.2.le hs _) hC.le).trans ?_
  rw [pow_succ]
  exact (show C * (h^n*h*2^(n+1+1)) = C*2^(n+1+1)*h * h^n by ring).trans_le
    (mul_le_of_le_one_left (pow_nonneg hp.le _) ha)



lemma central (hv : Calibrated v) (hd : Geometry d) (hl : Label d D)
    (hr : ρ < d.r₀) (hf : PulseFamily d D U γ ρ Y₀ p) (ht : Terms p)
    (hV : Reference v d D V) (n : ℕ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ x ∈ coreTube d D h,
      Bound (fun r => Z d V h x - Z (p.dataAt d r) (R₁ (p.dataAt d r) D) h x)
        (h^n + h^n) := by
  obtain ⟨M,hM⟩ := hV.2.2.2.1
  filter_upwards [error_bound c₀ ht hl n,error_rate hM n 0 0,eventually_mem_nhdsWithin]
    with h he he' hh x hx
  obtain ⟨y,hy,t,ht',rfl⟩ := hx
  let s := t/h
  have eq : h*s = t := mul_div_cancel₀ t (show 0 < h from hh).ne'
  have hs : |h*s| ≤ Real.sqrt h := eq.symm ▸ abs_le.mpr ht'
  rw [← eq]
  have h₁ := he' _ (hl.1 hy) _ hs
  simp only [logD,iteratedDeriv_zero,Real.exp_zero,mul_one] at h₁
  refine ((Bound.const (by rwa [Real.norm_eq_abs] : ‖jetError d V M (2*(n+1)) h y s‖ ≤ h^n)).sub
    (he _ (hl.1 hy) _ hs)).congr ?_
  intro r u h₁ h₂
  filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr one_pos) one_pos] with b hb
  let e := p.dataAt d (move r u b)
  have hw : e ∈ wide p d := line_mem p d h₁ h₂ (abs_lt.mpr hb).le
  have hi : (∑ j ∈ Finset.range (2*(n+1)+1), h^j * M j y s) =
      ∑ j ∈ Finset.range (2*(n+1)+1), h^j * W₁ e D j y s :=
    Finset.sum_congr rfl fun j _ => by rw [c₀.unique hv hd hl hr hf ht hV hM hw j hy]
  change Z d V h _ - Z e (R₁ e D) h _ = _ - jetError e (R₁ e D) (W₁ e D) _ _ _ _
  rw [jetError,jetError,hi,sub_sub_sub_cancel_right]
  rfl


end Corner.PulseMatch
