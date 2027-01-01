module
public import Resonant.RadialApprox.Trial

@[expose] public noncomputable section
namespace Corner.RadialApprox
open Set Filter Topology Metric MeasureTheory
open scoped Classical ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 350000
variable {N n k : ℕ} {v : Normal} {R : Family N} {a b c s r t h : ℝ}
  {i j : Bool} {f g u w : Line} {U V W : ℝ → Line} {K S : Set ℝ}
open Velocity
open ShellPolar ShellRadial RadialGround
open ShellInvariant ScaledLine
variable {D : Built v (0 : Field N) R} {χ η : Line} {L μ ν δ M : ℝ}

lemma shift_deriv (hf : ContDiff ℝ ∞ f) (r : ℝ) :
    HasDerivAt (fun x => f (x-1)) (deriv f (r-1)) r := by
  simpa only [mul_one] using! ((hf.differentiable (by simp) _).hasDerivAt.comp r
    ((hasDerivAt_id' r).sub_const (1:ℝ)))

lemma zoom_deriv (hf : ContDiff ℝ ∞ f) (h r : ℝ) :
    HasDerivAt (fun x => f ((x-1)/h)) (deriv f ((r-1)/h) * (1/h)) r :=
  (hf.differentiable (by simp) _).hasDerivAt.comp r
    (((hasDerivAt_id' r).sub_const (1:ℝ)).div_const h)

lemma trial_deriv (hv : Calibrated v) (hc : Cut χ (1/5)) (h : ℝ) :
    deriv (trial v χ h) = fun r =>
      (deriv χ (r-1) * v.φ ((r-1)/h) + χ (r-1)*(deriv v.φ ((r-1)/h)*(1/h))) /
        Real.sqrt h := by
  ext r
  exact (((shift_deriv hc.2.1 r).mul (zoom_deriv hv.smooth h r)).div_const _).deriv

lemma smooth_deriv (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (deriv f) :=
  (hf.of_le (by simp : (∞ : ℕ∞ω)+1 ≤ ∞)).deriv'

lemma trial_second (hv : Calibrated v) (hc : Cut χ (1/5)) (h r : ℝ) :
    deriv (deriv (trial v χ h)) r =
      (deriv (deriv χ) (r-1) * v.φ ((r-1)/h) +
       deriv χ (r-1) * (deriv v.φ ((r-1)/h) * (1/h)) +
       (deriv χ (r-1) * (deriv v.φ ((r-1)/h) * (1/h)) +
        χ (r-1) * (deriv (deriv v.φ) ((r-1)/h) * (1/h) * (1/h)))) / Real.sqrt h := by
  rw [trial_deriv hv hc]
  exact ((((shift_deriv (smooth_deriv hc.2.1) r).mul (zoom_deriv hv.smooth h r)).add
    ((shift_deriv hc.2.1 r).mul ((zoom_deriv (smooth_deriv hv.smooth) h r).mul_const
      (1/h)))).div_const _).deriv

lemma phi_second (hv : Calibrated v) (s : ℝ) :
    deriv (deriv v.φ) s = (2 * v.lower s + v.a)*v.φ s := by
  have h := hv.mode.2.2.2 s
  rw [A,iteratedDeriv_succ,iteratedDeriv_one] at h
  linarith

def normalError (v : Normal) (R : Family N) (χ : Line) (h r : ℝ) : ℝ :=
  (op N h 0 (potential R h) (trial v χ h) r + v.a * trial v χ h r) / h

def angularError (v : Normal) (χ : Line) (h r : ℝ) : ℝ :=
  ((1/r^2-1)/h) * trial v χ h r

lemma error_identity (v : Normal) (R : Family N) (χ : Line) (L : ℝ) (hh : 0 < h) :
    op N h L (potential R h) (trial v χ h) - (L-v.a) • trial v χ h =
      h • (normalError v R χ h + L • angularError v χ h) := by
  ext r
  simp only [op,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.add_apply,normalError,angularError]
  rw [zero_div,zero_add,div_eq_mul_inv L]
  simp only [div_eq_mul_inv]
  field_simp
  ring

end Corner.RadialApprox
