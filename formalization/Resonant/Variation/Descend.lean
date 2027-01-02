module
public import Resonant.Variation.Strip
public import Mathlib.Analysis.Complex.SqrtDeriv
public import Mathlib.Analysis.Complex.RemovableSingularity

/-! Descent of an even analytic function through the square map. The
choice of the square root has no effect on the descended function. -/
@[expose] public noncomputable section
namespace Corner.Variation
open MeasureTheory Set Filter Topology Metric
open scoped ContDiff NNReal Real ComplexConjugate
set_option autoImplicit false
variable {f : ℂ → ℂ} {x w : ℂ} {r R : ℝ}

lemma root_sq (z : ℂ) : (Complex.sqrt z)^2 = z := by
  by_cases hz : z = 0
  · simp [hz]
  rw [sqrt_eq_exp hz,sq,← Complex.exp_add,add_halves,Complex.exp_log hz]

lemma root_small (h : 0 < r) (hx : ‖x‖ < r^2) : ‖Complex.sqrt x‖ < r := by
  have he : ‖Complex.sqrt x‖^2 = ‖x‖ := by rw [← norm_pow,root_sq]
  nlinarith [norm_nonneg (Complex.sqrt x)]

def descend (f : ℂ → ℂ) := f ∘ Complex.sqrt

lemma descend_sq (he : Function.Even f) (x : ℂ) : descend f (x^2) = f x := by
  unfold descend
  rw [Function.comp_apply]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (root_sq (x^2)) with h|h
  · rw [h]
  · rw [h,he]

lemma descend_star (he : Function.Even f) (h : 0 < r)
    (hs : ∀ z, ‖z‖ < r → f (star z) = star (f z)) (hx : ‖x‖ < r^2) :
    descend f (star x) = star (descend f x) := by
  have hh : (star (Complex.sqrt x))^2 = star x := by rw [← star_pow,root_sq]
  exact (congrArg (descend f) hh.symm).trans
    ((descend_sq he _).trans (hs _ (root_small h hx)))

lemma local_root (hx : x ≠ 0) :
    ∃ g : ℂ → ℂ, DifferentiableAt ℂ g x ∧ ∀ᶠ y in 𝓝 x, g y ^ 2 = y := by
  let q := fun z : ℂ => z ^ 2
  have hne : Complex.sqrt x ≠ 0 := fun h => hx (by rw [← root_sq x,h]; norm_num)
  have hd : HasStrictDerivAt q (2 * Complex.sqrt x) (Complex.sqrt x) := by
    simpa [q,Pi.pow_def] using (hasStrictDerivAt_id (Complex.sqrt x)).pow 2
  have hp : 2 * Complex.sqrt x ≠ 0 := mul_ne_zero (by norm_num) hne
  let g := HasStrictDerivAt.localInverse q (2 * Complex.sqrt x) (Complex.sqrt x) hd hp
  have h : DifferentiableAt ℂ g (q (Complex.sqrt x)) := (hd.to_localInverse hp).hasDerivAt.differentiableAt
  have hh : ∀ᶠ y in 𝓝 (q (Complex.sqrt x)), g y ^ 2 = y := hd.eventually_right_inverse hp
  rw [show q (Complex.sqrt x) = x from root_sq _] at h hh
  exact ⟨g,h,hh⟩

lemma descend_analytic (he : Function.Even f) (h : 0 < r)
    (hf : ∀ z, ‖z‖ < r → AnalyticAt ℂ f z) (hx : ‖x‖ < r^2) :
    AnalyticAt ℂ (descend f) x := by
  have hp : 0 < r^2 := by positivity
  suffices DifferentiableOn ℂ (descend f) (ball 0 (r^2)) from
    this.analyticOnNhd isOpen_ball x (by simpa)
  apply (Complex.differentiableOn_compl_singleton_and_continuousAt_iff (ball_mem_nhds 0 hp)).mp
  constructor
  · intro z hz
    obtain ⟨g,hg,heq⟩ := local_root (show z ≠ 0 from hz.2)
    have hs : ‖g z‖ < r := by
      have h₁ : ‖g z‖^2 = ‖z‖ := by rw [← norm_pow,heq.self_of_nhds]
      have h₂ : ‖z‖ < r^2 := by simpa using hz.1
      nlinarith [norm_nonneg (g z)]
    apply DifferentiableAt.differentiableWithinAt
    refine ((hf _ hs).differentiableAt.comp z hg).congr_of_eventuallyEq ?_
    filter_upwards [heq] with y hy
    exact (congrArg (descend f) hy.symm).trans (descend_sq he _)
  · exact (hf _ (by simpa using h : ‖Complex.sqrt 0‖ < r)).continuousAt.comp
      (Complex.continuousAt_sqrt (Or.inl (by simp)))

end Corner.Variation
