module
public import Resonant.Ripple.Transfer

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


def ground (v : Normal) : Wave := toWave (row v.φ)

lemma ground_ok (hv : Calibrated v) : rapidWave (ground v) := (base hv).rapid

lemma dz_real (hu : Pulse U) : dz (toWave U) = toWave (Envelope.normal U) := by
  funext z x
  have he : ContDiff ℝ ∞ (U x) := (Envelope.smooth (hu.sym 0)).comp
    (contDiff_const.prodMk contDiff_id)
  exact ((he.differentiable (by simp) z).hasDerivAt.ofReal_comp).deriv

lemma radial_real (v : Normal) (hu : Pulse U) (z x : ℝ) :
    radial v (toWave U) z x = (applyNormal v (U x) z : ℂ) := by
  rw [radial,dz_real hu,dz_real hu.deriv]
  simp only [applyNormal,Corner.A,iteratedDeriv_succ,iteratedDeriv_zero,Envelope.normal,toWave]
  push_cast
  ring

lemma dz_tint (hf : rapidWave f) (l : ℝ → ℂ) : dz (f * angular l) = dz f * angular l :=
  funext fun z => funext fun x => ((has_dz hf z x).mul_const (l x)).deriv

lemma radial_tint (v : Normal) (hf : rapidWave f) (l : ℝ → ℂ) :
    radial v (f * angular l) = radial v f * angular l := by
  funext z x
  simp only [radial,dz_tint hf,dz_tint (dz_rapid hf),Pi.mul_apply]
  ring

lemma radial_ground (hv : Calibrated v) : radial v (ground v) = 0 := by
  funext z x
  rw [ground,radial_real _ (base hv),row,Envelope.kernel hv]
  exact Complex.ofReal_zero

lemma slope_ground (hv : Calibrated v) : dz (ground v) = axial (deriv v.φ) := dz_real (base hv)

lemma flat_ground (v : Normal) : dx (ground v) = 0 :=
  funext fun z => funext fun x => deriv_const x (v.φ z:ℂ)

lemma Window.transfer_ground (q : Window v M) (hv : Calibrated v) (hm : ModelSmooth M)
    (z x : ℝ) : q.transfer (ground v) z x = -((q.t:ℝ):ℂ)*betaZero v M x * v.φ z := by
  have ht := congrArg Complex.ofReal (q.ratio_eq hv hm)
  push_cast at ht
  rw [Window.transfer,Window.slow,flat_ground]
  simp only [ground,toWave,row,angular,drift,zero_add,Pi.mul_apply,
    Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Complex.ofReal_sub]
  linear_combination (avg (betaZero v M) - (betaZero v M x:ℂ)) * v.φ z * ht -
    (2*(M.ρ:ℂ)^2 * q.vel * q.ratio * (avg (betaZero v M) - (betaZero v M x:ℂ)) * v.φ z) *
      Complex.I_sq


end Corner.Ripple
