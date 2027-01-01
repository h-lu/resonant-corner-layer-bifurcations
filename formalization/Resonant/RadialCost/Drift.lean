module
public import Resonant.RadialCost.Pressure

@[expose] public noncomputable section
namespace Corner.RadialCost
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 520000
open Physical Outside Compression Velocity NormalGap RayForm
open SliceForm (tang tang_inner field size dot physical flat left right)
variable {N n : ℕ} {d : Data N} {x y z e w : E N} {D : Set (E N)} {T : Collar d}
  {u ψ p q : Field N} {U : Family N} {X Y : ℝ → E N} {χ η f g F G : Line}
  {v : Normal} {W : Coeff N} {r s t a b c h C B K M A L ε δ l R : ℝ} {i j m : ℕ}
open RayMoment (Row connection)
open TangentCost (trial)
variable {P Q : ℝ} {F₀ : E N → Line}

def drift (d : Data N) (χ : Line) (y : E N) (h : ℝ) (f : Line) (r : ℝ) :=
  h^2 * χ r ^ 2 * f r * (deriv f r - ell d y r * f r)

lemma local_drift (hd : Geometry d) (hy : y ∈ d.surface) (hc : Cut χ d.r₀)
    (hf : ContDiff ℝ ∞ f) (h : ℝ) : Local d (drift d χ y h f) := by
  intro t ht
  have hs := (hf.of_le (m := 1) (by simp)).contDiffAt (x := t)
  have hd' := (contDiff_infty_iff_deriv.mp hf).2
  exact ((contDiffAt_const.mul (((hc.2.1.of_le (by simp)).contDiffAt).pow 2)).mul hs).mul
    (((hd'.of_le (by simp)).contDiffAt).sub (((local_ell hd hy) _ ht).mul hs))

lemma drift_zero (hd : Geometry d) (hy : y ∈ d.surface) (hc : Cut χ d.r₀)
    (hf : ContDiff ℝ ∞ f) (h : ℝ) :
    (∫ r in window d, deriv (drift d χ y h f) r) = 0 := by
  have ha := neg_le_self hc.1.le
  have hl := local_drift hd hy hc hf h
  have hd' : ∀ t ∈ uIcc (-d.r₀) d.r₀,
      HasDerivAt (drift d χ y h f) (deriv (drift d χ y h f) t) t := by
    rw [uIcc_of_le ha]
    exact fun t ht => ((hl _ ht).differentiableAt one_ne_zero).hasDerivAt
  have hi : IntervalIntegrable (deriv (drift d χ y h f)) volume (-d.r₀) d.r₀ := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ha]
    exact hl.slope
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd' hi
  rw [intervalIntegral.integral_of_le ha,← integral_Icc_eq_integral_Ioc] at he
  refine he.trans ?_
  have h₁ := RefBuild.cut_off hc (s := -d.r₀) (by rw [abs_neg]; exact le_abs_self _)
  have h₂ := RefBuild.cut_off hc (s := d.r₀) (le_abs_self _)
  simp [drift,h₁,h₂]

lemma drift_diff (hd : Geometry d) (hy : y ∈ d.surface) (hc : Cut χ d.r₀)
    (hf : ContDiff ℝ ∞ f) (h : ℝ) (hr : r ∈ window d) :
    deriv (drift d χ y h f) r =
      (h^2 * (2*χ r*deriv χ r) * f r + h^2 * χ r ^ 2 * deriv f r) *
        (deriv f r - ell d y r * f r) +
      h^2 * χ r ^ 2 * f r * (deriv (deriv f) r -
        (deriv (ell d y) r * f r + ell d y r * deriv f r)) := by
  have ha := (hc.2.1.differentiable (by simp) r).hasDerivAt
  have hb := (hf.differentiable (by simp) r).hasDerivAt
  have hh := ((contDiff_infty_iff_deriv.mp hf).2.differentiable (by simp) r).hasDerivAt
  have he := (((local_ell hd hy) _ hr).differentiableAt one_ne_zero).hasDerivAt
  have hh' := ((((ha.pow 2).const_mul (h^2)).mul hb).mul (hh.sub (he.mul hb))).deriv
  norm_num at hh'
  exact hh'

end Corner.RadialCost
