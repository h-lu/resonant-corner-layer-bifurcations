module
public import Resonant.Ripple.Phase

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


namespace Window

variable (q : Window v M)

def mode (f : Wave) := f * angular q.spinor

def slow (f : Wave) : Wave :=
  dx f + (Complex.I * q.ratio) • (f * angular (fun x => (drift v M x:ℂ)))

def shift (f : Wave) : Wave := (Complex.I * q.vel) • f + (q.h:ℂ) • q.slow f

lemma mode_rapid (hb : Envelope.Smooth (betaZero v M)) (hf : rapidWave f) :
    rapidWave (q.mode f) := tint hf (q.spinor_circ hb)

lemma slow_rapid (hb : Envelope.Smooth (betaZero v M)) (hf : rapidWave f) :
    rapidWave (q.slow f) :=
  add_rapid (dx_rapid hf) (smul_rapid (tint hf (circular_real (smooth_drift hb))) _)

lemma shift_rapid (hb : Envelope.Smooth (betaZero v M)) (hf : rapidWave f) :
    rapidWave (q.shift f) :=
  add_rapid (smul_rapid hf _) (smul_rapid (q.slow_rapid hb hf) _)

lemma dz_mode (hf : rapidWave f) : dz (q.mode f) = q.mode (dz f) :=
  funext fun z => funext fun x => ((has_dz hf z x).mul_const (q.spinor x)).deriv

lemma dx_mode (hb : Envelope.Smooth (betaZero v M)) (hf : rapidWave f) :
    (q.h:ℂ) • dx (q.mode f) = q.mode (q.shift f) := by
  funext z x
  change (q.h:ℂ) * deriv (f z * q.spinor) x = _
  rw [((has_dx hf z x).mul (q.spinor_d hb x)).deriv]
  simp only [mode,shift,slow,vel,Pi.mul_apply,Pi.add_apply,Pi.smul_apply,angular,
    smul_eq_mul,Complex.ofReal_mul,Complex.ofReal_natCast]
  ring

lemma dxx_mode (hb : Envelope.Smooth (betaZero v M)) (hf : rapidWave f) :
    (q.h:ℂ) • (q.h:ℂ) • dx (dx (q.mode f)) = q.mode (q.shift (q.shift f)) := by
  rw [← smul_x (dx_rapid (q.mode_rapid hb hf)),q.dx_mode hb hf,q.dx_mode hb (q.shift_rapid hb hf)]

lemma slow_add (hf : rapidWave f) (hg : rapidWave g) :
    q.slow (f+g) = q.slow f + q.slow g := by
  rw [slow,slow,slow,add_x hf hg,add_mul,smul_add,add_add_add_comm]

lemma slow_scale (hf : rapidWave f) (α : ℂ) : q.slow (α • f) = α • q.slow f := by
  rw [slow,slow,smul_x hf,smul_mul_assoc,smul_add,smul_comm α]

lemma square (hb : Envelope.Smooth (betaZero v M)) (hf : rapidWave f) (z x : ℝ) :
    q.shift (q.shift f) z x = -(q.vel:ℂ)^2 * f z x +
      2*Complex.I*q.vel*q.h*q.slow f z x + (q.h:ℂ)^2*q.slow (q.slow f) z x := by
  have hh := q.slow_rapid hb hf
  rw [shift,shift,q.slow_add (smul_rapid hf _) (smul_rapid hh _),q.slow_scale hf,q.slow_scale hh]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  linear_combination (q.vel:ℂ)^2 * f z x * Complex.I_sq

end Window

lemma slowed {E : Window v M → Wave} (hv : Calibrated v) (hm : ModelSmooth M)
    (hb : Envelope.Smooth (betaZero v M)) (he : FiniteWaves E) :
    FiniteWaves (fun q : Window v M => q.slow (E q)) :=
  he.angle.add (FiniteWaves.scale ((Limited.const Complex.I).mul (ratio_limit hv hm))
    (he.color (circular_real (smooth_drift hb))))


end Corner.Ripple
