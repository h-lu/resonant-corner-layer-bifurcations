module
public import Resonant.Ripple.Defect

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


namespace Window

variable (q : Window v M)

def rear (U V : ℝ → Line) : Axis → Wave :=
  ![ ((q.t:ℝ):ℂ) • q.adjust U V,
     ((q.t:ℝ):ℂ) • dz (q.adjust U V),
     ((Complex.I*q.vel) * ((q.t:ℝ):ℂ)) • q.adjust U V + q.slow (q.amp U V)]

theorem parts (hv : Calibrated v) (hm : ModelSmooth M) (hc : Corrections v M U V)
    (j : Axis) :
    Flux.part q.h (q.wave U V) j =
      q.mode (q.front j + (q.h:ℂ) • q.rear U V j) := by
  have hu := (amp_finite hv hm hc).rapid q
  have ha := (adjust_finite hv hm hc).rapid q
  fin_cases j
  · funext z x
    change ((1:ℝ):ℂ) * q.mode (q.amp U V) z x =
      q.mode (ground v + (q.h:ℂ) • ((q.t:ℝ):ℂ) • q.adjust U V) z x
    rw [Complex.ofReal_one,one_mul,smul_smul,amp]
  · funext z x
    change ((1:ℝ):ℂ) * dz (q.mode (q.amp U V)) z x =
      q.mode (axial (deriv v.φ) + (q.h:ℂ) • ((q.t:ℝ):ℂ) • dz (q.adjust U V)) z x
    rw [Complex.ofReal_one,one_mul,q.dz_mode hu,amp,add_z (ground_ok hv) (smul_rapid ha _),
      smul_z ha,smul_smul,slope_ground hv]
  change (q.h:ℂ) • dx (q.mode (q.amp U V)) =
    q.mode ((Complex.I*q.vel) • ground v +
      (q.h:ℂ) • (((Complex.I*q.vel)*((q.t:ℝ):ℂ)) • q.adjust U V + q.slow (q.amp U V)))
  rw [q.dx_mode hc.beta hu,shift,amp,smul_add,smul_add,smul_smul,smul_smul,← add_assoc]
  rw [show Complex.I * q.vel * (q.h * ((q.t:ℝ):ℂ)) =
    q.h * (Complex.I * q.vel * ((q.t:ℝ):ℂ)) by ring]

end Window

lemma rear_finite (hv : Calibrated v) (hm : ModelSmooth M) (hc : Corrections v M U V)
    (j : Axis) : FiniteWaves (fun q : Window v M => q.rear U V j) := by
  have ha := adjust_finite hv hm hc
  fin_cases j
  · exact FiniteWaves.scale time_limit ha
  · exact FiniteWaves.scale time_limit ha.normal
  exact (FiniteWaves.scale (((Limited.const Complex.I).mul (vel_limit hm)).mul time_limit) ha).add
    (slowed hv hm hc.beta (amp_finite hv hm hc))


end Corner.Ripple
