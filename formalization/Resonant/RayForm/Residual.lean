module
public import Resonant.RayForm.Potential

@[expose] public noncomputable section
namespace Corner.RayForm
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 470000
variable {V f g w φ : Line} {v : Normal} {r s t a b c h q M L R δ ε γ : ℝ}
  {n : ℕ} {j : LineJet}
open Physical Outside Compression Velocity
variable {N : ℕ} {d : Data N} {D : Set (E N)} {x y : E N} {T : Collar d}
  {u ψ : Field N} {U : Family N} {χ η : Line} {B C A c₀ l : ℝ}
variable {ρ : ℝ} {k : Line}
open NormalGap
variable {W : Coeff N} {P Q : Line} {K H : ℝ}
lemma base_ode (hv : Calibrated v) (hd : Geometry d) (hl : Label d D) (hy : y ∈ D)
    (hh : 0 < h) (r : ℝ) :
    h^2 * deriv (deriv (bare v d h y)) r =
      (2*W₀ v d D y (r/h) + alpha v d y)*bare v d h y r := by
  have hs := hl.1 hy
  have he := (Corner.Dilation.classical (div_pos (root_pos hd hs) hh) hv.mode).2.2.2 r
  rw [← bare_eq hd hs h,Corner.A,Corner.Dilation.potential] at he
  simp only [iteratedDeriv_succ,iteratedDeriv_zero] at he
  rw [Zoom.W_value hd hl hs,ite_eq_left hy,alpha,← root_sq hd hs]
  change _ = (2 * (Zoom.root d y ^ 2 * v.lower (Zoom.root d y * (r/h))) + _) * _
  rw [show Zoom.root d y/h*r = Zoom.root d y*(r/h) by ring,div_pow] at he
  field_simp at he
  rw [mul_div_assoc (Zoom.root d y) r h] at he
  linarith only [he]

lemma shape_smooth (hv : Calibrated v) (hd : Geometry d) (hy : y ∈ d.surface)
    (hc : Cut χ d.r₀) (h : ℝ) : ContDiff ℝ ∞ (shape v d χ h y) := by
  rw [show shape v d χ h y = χ * bare v d h y from funext fun _ => shape_eq]
  exact hc.2.1.mul (smooth_base hv hd hy h)

lemma shape_diff (hv : Calibrated v) (hd : Geometry d) (hy : y ∈ d.surface)
    (hc : Cut χ d.r₀) (h : ℝ) : deriv (shape v d χ h y) =
      deriv χ * bare v d h y + χ * deriv (bare v d h y) := by
  rw [show shape v d χ h y = χ * bare v d h y from funext fun _ => shape_eq]
  exact funext fun t => deriv_mul (hc.2.1.differentiable (by simp) t)
    ((smooth_base hv hd hy h).differentiable (by simp) t)

lemma shape_second (hv : Calibrated v) (hd : Geometry d) (hy : y ∈ d.surface)
    (hc : Cut χ d.r₀) (h r : ℝ) : deriv (deriv (shape v d χ h y)) r =
      deriv (deriv χ) r * bare v d h y r + 2*deriv χ r * deriv (bare v d h y) r +
        χ r * deriv (deriv (bare v d h y)) r := by
  have ha := (contDiff_infty_iff_deriv.mp hc.2.1)
  have hb := (contDiff_infty_iff_deriv.mp (smooth_base hv hd hy h))
  have ha' := ha.2.differentiable (by simp) r
  have hb' := hb.2.differentiable (by simp) r
  rw [shape_diff hv hd hy hc,deriv_add (ha'.mul (hb.1 r)) ((ha.1 r).mul hb'),
    deriv_mul ha' (hb.1 r),deriv_mul (ha.1 r) hb']
  ring

def residual (v : Normal) (d : Data N) (U : Family N) (χ : Line) (h : ℝ)
    (y : E N) (r : ℝ) :=
  (-h^2 * deriv (deriv (shape v d χ h y)) r +
    (Z d U h (d.atR y r) + alpha v d y)*shape v d χ h y r) / h

lemma residual_eq (hv : Calibrated v) (hd : Geometry d) (hl : Label d D)
    (hy : y ∈ D) (hc : Cut χ d.r₀) (hh : 0 < h) :
    residual v d U χ h y = fun r => mismatch v d D U h y r * shape v d χ h y r -
      ((h * deriv (deriv χ) r) * bare v d h y r +
        (2 * deriv χ r) * (h * deriv (bare v d h y) r)) := by
  funext r
  rw [residual,mismatch,shape_second hv hd (hl.1 hy) hc,shape_eq]
  field_simp
  linear_combination -χ r * base_ode hv hd hl hy hh r


end Corner.RayForm
