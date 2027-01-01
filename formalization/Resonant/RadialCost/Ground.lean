module
public import Resonant.RadialCost.Drift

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

def defect (v : Normal) (d : Data N) (D : Set (E N)) (U : Family N)
    (h : ℝ) (y : E N) (r : ℝ) :=
  Z d U h (d.atR y r) - 2*W₀ v d D y (r/h)

lemma derivative (hv : Calibrated v) (hd : Geometry d) (hy : y ∈ d.surface)
    (hc : Cut χ d.r₀) (hr : r ∈ window d) (h : ℝ) :
    halfJac d y r * deriv (kernel v d χ h y) r =
      deriv χ r * bare v d h y r + χ r * deriv (bare v d h y) r -
        ell d y r * (χ r * bare v d h y r) := by
  have hs := (shape_smooth hv hd hy hc h).differentiable (by simp) r
  have hj := (half_reg hd hy hr).differentiableAt (by decide)
  have hp := half_pos hd hy hr
  unfold kernel
  rw [deriv_fun_div hs hj hp.ne',vertical hd hy hr,logarithmic,shape_diff hv hd hy hc]
  simp only [Pi.add_apply,Pi.mul_apply,shape_eq]
  field_simp

set_option maxHeartbeats 850000 in
lemma identity (hv : Calibrated v) (hd : Geometry d) (hl : Label d D) (hy : y ∈ D)
    (hc : Cut χ d.r₀) (hh : 0 < h) (hr : r ∈ window d) (U : Family N) (l : ℝ) :
    form d U h l y (kernel v d χ h y) (kernel v d χ h y) r =
      deriv (drift d χ y h (bare v d h y)) r +
        h^2 * (pressure d χ y r * bare v d h y r ^ 2) +
        defect v d D U h y r * shape v d χ h y r ^ 2 -
        (alpha v d y+l) * shape v d χ h y r ^ 2 := by
  have hs := hl.1 hy
  have ht : halfJac d y r * kernel v d χ h y r = shape v d χ h y r :=
    mul_div_cancel₀ _ (half_pos hd hs hr).ne'
  have he : form d U h l y (kernel v d χ h y) (kernel v d χ h y) r =
      h^2 * (halfJac d y r * deriv (kernel v d χ h y) r)^2 +
        (Z d U h (d.atR y r)-l) * (halfJac d y r * kernel v d χ h y r)^2 := by
    rw [form,← half_sq hd hs hr]
    ring
  rw [he,ht,derivative hv hd hs hc hr,drift_diff hd hs hc (smooth_base hv hd hs h) h hr,
    pressure,defect,shape_eq]
  linear_combination -(χ r ^ 2 * bare v d h y r) * base_ode hv hd hl hy hh r

end Corner.RadialCost
