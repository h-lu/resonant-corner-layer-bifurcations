module
public import Resonant.Branches.Criterion

@[expose] public noncomputable section
namespace Corner.Turning
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
open scoped ContDiff
variable {f g : Line} {r d e c a b l u x y t : ℝ}

open Physical Nonlinear Folds Reduce Crossing Isolate
variable {N : ℕ} {B : Base N} {φ : Field N} {h : ℝ} {u w v z : X B}

variable {P Q : ℝ → X B}

lemma tangent (hs : DifferentiableAt ℝ P x) (hf : DifferentiableAt ℝ f x)
    (he : ∀ᶠ y in 𝓝 x, eqn a (P y) 0 = (f y)^2 • z) :
    L a (P x) (deriv P x) = (2*f x*deriv f x) • z := by
  have hl := deriv_eqn (hasDerivAt_const x a) hs.hasDerivAt (hasDerivAt_const x (0:X B))
  have hr := (hf.hasDerivAt.pow 2).smul_const z
  have hd := hl.unique (hr.congr_of_eventuallyEq he)
  norm_num at hd
  exact hd

lemma vertical (hs : ContDiffAt ℝ ∞ P x) (hf : ContDiffAt ℝ ∞ f x)
    (he : ∀ᶠ y in 𝓝 x, eqn a (P y) 0 = (f y)^2 • z)
    (h₀ : f x = 0) (hn : deriv f x ≠ 0)
    (hz : covector a (P x) (deriv P x) z ≠ 0) :
    L a (P x) (deriv P x) = 0 ∧ pair B (deriv P x) (deriv P x * deriv P x) ≠ 0 := by
  have ht : ∀ᶠ y in 𝓝 x, L a (P y) (deriv P y) = (2*f y*deriv f y) • z := by
    filter_upwards [he.eventually_nhds,
      (hs.of_le (show (2:ℕ∞ω) ≤ ∞ by simp)).eventually (by simp),
      (hf.of_le (show (2:ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)] with y h₁ h₂ h₃
    exact tangent (h₂.differentiableAt (by simp)) (h₃.differentiableAt (by simp)) h₁
  have hw := ht.self_of_nhds
  rw [h₀,mul_zero,zero_mul,zero_smul] at hw
  have hL := deriv_L (hasDerivAt_const x a) (hs.differentiableAt (by simp)).hasDerivAt
    ((hs.derivWithin (m := ∞) (by simp)).differentiableAt (by simp)).hasDerivAt
  have hR := ((((hf.differentiableAt (by simp)).hasDerivAt.const_mul 2).mul
    ((hf.derivWithin (m := ∞) (by simp)).differentiableAt (by simp)).hasDerivAt)).smul_const z
  have hh := hL.unique (hR.congr_of_eventuallyEq ht)
  rw [zero_smul,add_zero,h₀,mul_zero,zero_mul,add_zero] at hh
  have h := congrArg (covector a (P x) (deriv P x)) hh
  rw [map_add,covector_L hw,zero_add,map_smul,smul_eq_mul,covector_S hw,map_smul,smul_eq_mul] at h
  refine ⟨hw,fun hc => ?_⟩
  rw [hc,mul_zero,mul_zero] at h
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hn) hn) hz h.symm

lemma horizontal (hs : DifferentiableAt ℝ P t) (hq : DifferentiableAt ℝ Q t)
    (ha : DifferentiableAt ℝ g t) {m : Line} (hm : DifferentiableAt ℝ m t)
    (hf : DifferentiableAt ℝ f t)
    (he : ∀ᶠ y in 𝓝 t, eqn (g y) (P y) 0 = (m y + (f y)^2) • Q y)
    (h₀ : f t = 0) (hm₀ : m t = 0) (hn : deriv m t ≠ 0)
    (hw : L (g t) (P t) w = 0) (hz : covector (g t) (P t) w (Q t) ≠ 0) :
    speed (g t) (P t) w ≠ 0 := by
  have hl := deriv_eqn ha.hasDerivAt hs.hasDerivAt (hasDerivAt_const t (0:X B))
  have hr := (hm.hasDerivAt.add (hf.hasDerivAt.pow 2)).smul hq.hasDerivAt
  have hd := hl.unique (hr.congr_of_eventuallyEq he)
  norm_num [hm₀,h₀] at hd
  have h := congrArg (covector (g t) (P t) w) hd
  rw [map_add,covector_L hw,zero_add,map_smul,smul_eq_mul,← speed,map_smul,smul_eq_mul] at h
  intro h0
  rw [h0,mul_zero] at h
  exact mul_ne_zero hn hz h.symm

end Corner.Turning
