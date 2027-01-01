module
public import Resonant.Ripple.Radial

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


def shade (U : ℝ → Line) (r : Line) : Wave := toWave U * angular (fun x => (r x:ℂ))

lemma shade_ok {r : Line} (hu : Pulse U) (hr : Envelope.Smooth r) : rapidWave (shade U r) :=
  tint hu.rapid (circular_real hr)

lemma radial_shade (v : Normal) (hu : Pulse U) (r : Line) (z x : ℝ) :
    radial v (shade U r) z x = (applyNormal v (U x) z:ℂ) * r x := by
  rw [shade,radial_tint _ hu.rapid,Pi.mul_apply,Pi.mul_apply,radial_real _ hu]
  rfl

namespace Window

variable (q : Window v M)

def adjust (U V : ℝ → Line) : Wave :=
  (-1:ℂ) • toWave U +
    ((-1:ℂ) * q.vel * q.vel) • shade V (Shear.warp M) +
    ((Complex.I * M.ρ^2 / 2) * q.vel) • shade (dilation v) (Shear.twist M)

def amp (U V : ℝ → Line) : Wave := ground v + ((q.h:ℂ)*((q.t:ℝ):ℂ)) • q.adjust U V

lemma radial_adjust (hv : Calibrated v) (hm : ModelSmooth M) (hc : Corrections v M U V)
    (z x : ℝ) : radial v (q.adjust U V) z x =
      -((potential M x z:ℂ)-betaZero v M x) * v.φ z -
      (q.vel:ℂ)^2*Shear.warp M x*z*v.φ z -
      Complex.I * M.ρ^2 * q.vel * Shear.twist M x * (v.φ z + (2:ℂ)*z*deriv v.φ z) := by
  have hu := hc.direct.1.rapid
  have hw := shade_ok hc.slope.1 (Shear.warp_reg (frame hm))
  have ht := shade_ok (dilation_rapid hv) (Shear.twist_reg (frame hm))
  rw [adjust,radial_add _ (add_rapid (smul_rapid hu _) (smul_rapid hw _)) (smul_rapid ht _),
    radial_add _ (smul_rapid hu _) (smul_rapid hw _),radial_scale _ hu,radial_scale _ hw,
    radial_scale _ ht]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,radial_real _ hc.direct.1,
    radial_shade _ hc.slope.1,radial_shade _ (dilation_rapid hv),hc.potential_eq,hc.tilt_eq,
    dilation_eq hv,potential]
  push_cast
  ring

end Window

lemma adjust_finite (hv : Calibrated v) (hm : ModelSmooth M) (hc : Corrections v M U V) :
    FiniteWaves (fun q : Window v M => q.adjust U V) := by
  have hw := shade_ok hc.slope.1 (Shear.warp_reg (frame hm))
  have ht := shade_ok (dilation_rapid hv) (Shear.twist_reg (frame hm))
  have hl := vel_limit hm (v := v)
  exact ((FiniteWaves.scale (Limited.const (-1)) (.fixed hc.direct.1.rapid)).add
    (.scale (((Limited.const (-1)).mul hl).mul hl) (.fixed hw))).add
      (.scale ((Limited.const (Complex.I * M.ρ^2 / 2)).mul hl) (.fixed ht))

lemma amp_finite (hv : Calibrated v) (hm : ModelSmooth M) (hc : Corrections v M U V) :
    FiniteWaves (fun q : Window v M => q.amp U V) :=
  (FiniteWaves.fixed (ground_ok hv)).add (.scale (step_limit.mul time_limit)
    (adjust_finite hv hm hc))


end Corner.Ripple
