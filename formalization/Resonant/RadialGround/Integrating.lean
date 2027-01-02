module
public import Resonant.RadialGround.First

@[expose] public noncomputable section
namespace Corner.RadialGround
open Set Filter Topology Metric MeasureTheory
open scoped Classical ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 300000
variable {N l k n : ℕ} {v : Normal} {d e : Data N} {x y z : E N} {p q : Field N}
  {U R V : Family N} {a b c h r s t L A I : ℝ} {χ : Line} {H : ℕ → ℝ}
open Harmonic ShellPolar
variable {w : E N} {m i j : ℕ} {F G : Field N}

open Shell Physical
variable {f g u V₀ W₀ : Line} {ψ Y : Field N} {μ ν : ℝ}
open ShellRadial
variable {φ η : Line} {j : ℕ}

lemma propagate (hf : ContinuousOn f band) (hd : ∀ t ∈ interiorR, DifferentiableAt ℝ f t)
    (hc : ∀ t ∈ interiorR, |deriv f t| ≤ c * f t) (hp : ∀ t ∈ band, 0 ≤ f t)
    (hr : r ∈ band) (hz : f r = 0) : EqOn f 0 band := by
  let g (a : ℝ) := fun t : ℝ => Real.exp (a*t) * f t
  have hg (a : ℝ) : ContinuousOn (g a) band :=
    (show Continuous (fun t : ℝ => Real.exp (a*t)) by fun_prop).continuousOn.mul hf
  have he (a : ℝ) (t : ℝ) (ht : t ∈ interiorR) :
      HasDerivAt (g a) (Real.exp (a*t) * (deriv f t + a * f t)) t := by
    convert (((hasDerivAt_id' t).const_mul a).exp.mul (hd t ht).hasDerivAt) using 1
    ring
  have hm : MonotoneOn (g c) band := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) (hg c)
      (f' := fun t => Real.exp (c*t) * (deriv f t + c*f t))
    · rw [interior_Icc]
      exact fun t ht => (he c t ht).hasDerivWithinAt
    rw [interior_Icc]
    exact fun t ht => mul_nonneg (Real.exp_pos _).le (by linarith [(abs_le.mp (hc t ht)).1])
  have ha : AntitoneOn (g (-c)) band := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) (hg (-c))
      (f' := fun t => Real.exp (-c*t) * (deriv f t + -c*f t))
    · rw [interior_Icc]
      exact fun t ht => (he (-c) t ht).hasDerivWithinAt
    rw [interior_Icc]
    exact fun t ht => mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      (by linarith [(abs_le.mp (hc t ht)).2])
  intro t ht
  have aux (a : ℝ) (h : g a t ≤ g a r) : f t ≤ 0 := by
    unfold g at h
    rw [hz,mul_zero] at h
    exact nonpos_of_mul_nonpos_right h (Real.exp_pos _)
  apply le_antisymm _ (hp t ht)
  rcases le_total t r with h|h
  · exact aux c (hm ht hr h)
  exact aux (-c) (ha hr ht h)

lemma norm_estimate (x y a b : ℝ) :
    |2*x*y + 2*y*(a*x-b*y)| ≤ (|1+a|+|2*b|)*(x^2+y^2) := by
  rw [show 2*x*y + 2*y*(a*x-b*y) = (1+a)*(2*x*y)-2*b*y^2 by ring,add_mul |1+a|]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul (2*b),abs_of_nonneg (sq_nonneg y)]
  have h₁ : |2*x*y| ≤ x^2+y^2 := abs_le.mpr
    ⟨by nlinarith [sq_nonneg (x+y)],two_mul_le_add_sq _ _⟩
  gcongr
  exact le_add_of_nonneg_left (sq_nonneg _)


end Corner.RadialGround
