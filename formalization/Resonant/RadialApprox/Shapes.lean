module
public import Resonant.RadialApprox.Derivative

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

def slope (v : Normal) (R : Family N) (h s : ℝ) : ℝ :=
  (potential R h (1+h*s) - 2 * v.lower s)/h

def curvature (N : ℕ) (t : ℝ) := ((N:ℝ)-1)/(1+t)
def angularSlope (t : ℝ) := -(2+t)/(1+t)^2

lemma zone_pos (ht : t ∈ zone) : 0 < 1+t := by linarith [ht.1]

lemma angular_pull (hh : 0 < h) (hs : h*s ∈ zone) (v : Normal) (χ : Line) :
    pull h (angularError v χ h) s = angularSlope (h*s) * s * (χ (h*s) * v.φ s) := by
  have ht := zone_pos hs
  rw [← trial_pull hh v χ s,pull,pull,angularError,angularSlope]
  field_simp
  ring

lemma normal_pull (hv : Calibrated v) (hc : Cut χ (1/5))
    (hh : 0 < h) (R : Family N) (s : ℝ) :
    pull h (normalError v R χ h) s =
      (slope v R h s * χ (h*s) -
        h * (deriv (deriv χ) (h*s) + curvature N (h*s) * deriv χ (h*s))) * v.φ s -
      (2 * deriv χ (h*s) + curvature N (h*s) * χ (h*s)) * deriv v.φ s := by
  rw [pull,normalError,op,trial_second hv hc,trial_deriv hv hc,zero_div,zero_add,
    add_sub_cancel_left,mul_div_cancel_left₀ _ hh.ne',phi_second hv]
  simp only [trial,add_sub_cancel_left,mul_div_cancel_left₀ _ hh.ne',slope,curvature]
  have ht := Real.sqrt_pos.mpr hh
  generalize ((N:ℝ)-1)/(1+h*s) = m
  field_simp
  ring

lemma errors_zero (hc : Cut χ (1/5)) (v : Normal) (R : Family N) (h s : ℝ)
    (hs : h*s ∉ zone) :
    pull h (normalError v R χ h) s = 0 ∧ pull h (angularError v χ h) s = 0 := by
  have hz := trial_zero hc v h (r := 1+h*s) (by rwa [add_sub_cancel_left])
  simp [pull,normalError,op,angularError,hz.eq_of_nhds,hz.deriv_eq,hz.deriv.deriv_eq]

end Corner.RadialApprox
