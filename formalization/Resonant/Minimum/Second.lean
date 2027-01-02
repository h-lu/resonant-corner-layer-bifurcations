module
public import Resonant.Minimum.First

@[expose] public noncomputable section
namespace Corner.Minimum
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 460000
open Physical Nonlinear Folds Reduce RankOne Directional Control
variable {N : ℕ} {d : Data N} {D K : Set (E N)} {v : Normal} {U V V₀ : Family N}
  {x y z : E N} {ψ f g φ : Field N} {χ η w : Line} {a b c r s t h C ε : ℝ}
  {H l : ℕ → ℝ} {Ψ : ℕ → Field N} {L γ ρ d₀ J₂ : ℝ}
  {p : Pulses N} {i k n j : ℕ} {m : ℤ}
  {W Y B₀ : Coeff N} {F G Z₀ : E N → Line} 
  {A₀ W₀ : Past N} {Y₀ : Set (Field N)} {p₀ T₀ pwr : ℝ}
  {Ξ : ℕ → Controls → ScalarChart N} {u : Field N} {r₀ r₁ : Controls}
  {B : Base N} {u₀ v₀ w₀ a₀ b₀ z₀ : X B} {Φ : RealChart N}
  {T : Outside.Collar B.d} {M : Annulus.Frame B.d D ρ}
open Isolate Corner.Complement
variable {Z₁ V₁ : ℝ → X B} {μ : Line} {f₀ g₀ : X B}
variable {κ θ β : ℝ} {σ : ℕ → ℝ}
open Slope
variable {g₁ y₁ c₁ G₁ : ℕ → Controls → Line} {hh : Down p.H}

lemma square_second {b : Line} (hb : ContDiffAt ℝ ∞ b 0) :
    iteratedDeriv 2 (fun t => (b t)^2/4) 0 =
      (deriv b 0)^2 / 2 + b 0 * (iteratedDeriv 2 b 0 * (1/2)) := by
  rw [iteratedDeriv_div_const]
  have h₂ : ContDiffAt ℝ 2 b 0 := hb.of_le (by simp)
  simp only [sq,iteratedDeriv_fun_mul h₂ h₂]
  norm_num [Finset.sum_range_succ,Nat.choose,iteratedDeriv_zero,iteratedDeriv_one]
  ring

lemma second_rule {ν : ℝ} {b f g r : Line}
    (hb : ContDiffAt ℝ ∞ b 0) (hg : ContDiffAt ℝ ∞ g 0) (hr : ContDiffAt ℝ ∞ r 0)
    (he : f =ᶠ[𝓝 0] fun t => (ν*g t - (b t)^2/4) + r t) :
    iteratedDeriv 2 f 0 + (deriv b 0)^2/2 =
      ν * iteratedDeriv 2 g 0 - b 0 * (iteratedDeriv 2 b 0 * (1/2)) + iteratedDeriv 2 r 0 := by
  have h₁ : ContDiffAt ℝ 2 (fun t => ν*g t) 0 :=
    (contDiffAt_const (c := ν)).mul (hg.of_le (by simp))
  have h₂ : ContDiffAt ℝ 2 (fun t => (b t)^2/4) 0 := ((hb.pow 2).div_const 4).of_le (by simp)
  rw [he.iteratedDeriv_eq 2,iteratedDeriv_fun_add (h₁.sub h₂) (hr.of_le (by simp)),
    iteratedDeriv_fun_sub h₁ h₂,iteratedDeriv_const_mul_field,square_second hb]
  ring

lemma Estimates.curvature (he : Estimates hh Ξ g₁ y₁ c₁) :
    Control.Rapid p.H (fun i r => iteratedDeriv 2 (Ξ i r).m 0 + (deriv (Ξ i r).b 0)^2/2) := by
  obtain ⟨σ,G,hc,hf⟩ := he.exact_formula
  have h₁ := (nu_small hh).left (he.regular_sum.poly 2) hh
  have h₂ := he.eigen_zero.left ((he.eigen.poly 2).mul (Rate.fixed p.H (1/2:ℝ)).poly hh) hh
  refine ((h₁.sub h₂).add hc.second).congr ?_
  filter_upwards [hf,he.regular_sum.regular,he.eigen.regular,regular_cubic hc]
    with i hi hj hk hl r u hr hu
  filter_upwards [hi r u hr hu,hj r u hr hu,hk r u hr hu,hl r u hr hu] with a ha hg hb hG
  refine second_rule hb hg hG ?_
  filter_upwards [ha] with t ht
  rw [ht]
  simp only [terms]
  ring


end Corner.Minimum
