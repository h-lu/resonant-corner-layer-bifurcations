module
public import Resonant.Ripple.Rows

@[expose] public noncomputable section
namespace Corner.Ripple
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {S : Scale} {M : Cylinder} {v : Normal} {L : Levels}
  {u w f g : Wave} {y y' : H} {r s : graph S.A} {a h t b c C : ℝ}
  {i j : Axis} {p : Plane} {z x : ℝ} {G : Axis → Wave} {α β : ℂ}
open Carrier
variable {ι : Type} {F G₀ : ι → Wave} {d e : ι → ℂ} {l : ℝ → ℂ}
variable {q : Window v M} {U V : ℝ → Line} {m : ℕ}
open Envelope


lemma tilt_d (hv : Calibrated v) (z x : ℝ) :
    Envelope.normal (tilt v) x z = v.φ z + z*deriv v.φ z := by
  have he := ((hasDerivAt_id' z).mul
    ((hv.smooth.differentiable (by simp) z).hasDerivAt)).deriv
  rw [one_mul] at he
  exact he

lemma dz_shade (hu : Pulse U) (r : Line) :
    dz (shade U r) = shade (Envelope.normal U) r := by
  rw [shade,dz_tint hu.rapid,dz_real hu]
  rfl

namespace Window

variable (q : Window v M)

lemma row1_d (hv : Calibrated v) (hm : ModelSmooth M) (z x : ℝ) :
    dz q.row1 z x = -((deriv v.φ z:ℝ):ℂ) * Shear.volumeZ M x -
      Complex.I*M.ρ^2*q.vel*Shear.twist M x * ((v.φ z:ℂ) + z*deriv v.φ z) := by
  have hg := base hv
  have ht : Pulse (tilt v) := hg.times
  have h₀ := shade_ok hg (Shear.volume_reg (frame hm))
  have h₁ := shade_ok ht (Shear.twist_reg (frame hm))
  rw [row1,add_z (smul_rapid h₀ _) (smul_rapid h₁ _),smul_z h₀,smul_z h₁,
    dz_shade hg,dz_shade ht]
  simp only [shade,Pi.add_apply,Pi.mul_apply,Pi.smul_apply,smul_eq_mul,toWave,angular,tilt_d hv]
  simp only [Envelope.normal,row]
  push_cast
  ring

lemma leading_div (hv : Calibrated v) (hm : ModelSmooth M) (z x : ℝ) :
    q.divisor q.flow z x = (potential M x z:ℂ) * v.φ z +
      (q.vel:ℂ)^2*Shear.warp M x*z*v.φ z +
      Complex.I * M.ρ^2 * q.vel * Shear.twist M x * (v.φ z + (2:ℂ)*z*deriv v.φ z) := by
  change (row0 (v := v) (M := M) z x - dz q.row1 z x) -
    Complex.I*q.vel*q.row2 z x = _
  rw [q.row1_d hv hm]
  simp only [row0,row2,shade,toWave,angular,tiltedSlope,tilt,row,Pi.add_apply,Pi.mul_apply,
    Pi.smul_apply,smul_eq_mul]
  push_cast
  linear_combination - ((q.vel:ℂ)^2 * Shear.warp M x*z*v.φ z) * Complex.I_sq

theorem cancel (hv : Calibrated v) (hm : ModelSmooth M) (hc : Corrections v M U V) :
    ((q.t:ℝ):ℂ) • radial v (q.adjust U V) + q.transfer (ground v) +
      ((q.t:ℝ):ℂ) • q.divisor q.flow = 0 := by
  funext z x
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,q.radial_adjust hv hm hc,
    q.transfer_ground hv hm,q.leading_div hv hm,Pi.zero_apply]
  ring

end Window


end Corner.Ripple
