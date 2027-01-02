module
public import Resonant.Ripple.Major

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
variable {A₀ B₀ : Window v M → Wave}


def trunc (S : Scale) (M : Cylinder) (i j : Axis) (h : ℝ) (p : Strip.Plane) :=
  Shear.normalized S M i j h p - h * Shear.leading M p i j

lemma constant_front {r : Line} (hm : ModelSmooth M)
    (he : Shear.Expansion S M i j) (hr : Decay.Exponential r) (hc : Continuous r) :
    Second (fun q : Window v M => coef (trunc S M i j) q (axial r)) := by
  obtain ⟨C,hC,h⟩ := he.weighted hm hr hc 2
  refine ⟨C,hC,?_⟩
  filter_upwards [toward.eventually h] with q hh z x
  simpa only [coef,axial,← Complex.ofReal_mul,Complex.norm_real,Real.norm_eq_abs,
    Shear.width,trunc] using hh (z,x)

lemma front_bound (hv : Calibrated v) (hm : ModelSmooth M) (he : Shear.Expansion S M i j) :
    Second (fun q : Window v M => coef (trunc S M i j) q (q.front j)) := by
  have hg (j : Axis) (hj : Shear.Expansion S M i j) :=
    constant_front (v := v) hm hj hv.tail.value hv.smooth.continuous
  fin_cases j
  · exact hg 0 he
  · exact constant_front hm he hv.tail.slope (contDiff_infty_iff_deriv.mp hv.smooth).2.continuous
  have hk := Second.scale ((Limited.const Complex.I).mul (vel_limit hm)) (hg 2 he)
  convert hk using 1
  funext q z x
  change (trunc S M i 2 q.h (z,x):ℂ) * (Complex.I*q.vel*(v.φ z:ℂ)) =
    Complex.I*q.vel*((trunc S M i 2 q.h (z,x):ℂ) * v.φ z)
  ring

namespace Window

variable (q : Window v M)

def error (S : Scale) (U V : ℝ → Line) (i j : Axis) : Wave :=
  coef (trunc S M i j) q (q.front j) +
    (q.h:ℂ) • coef (Shear.normalized S M i j) q (q.rear U V j)

lemma difference (hv : Calibrated v) (hm : ModelSmooth M) (hc : Corrections v M U V)
    (S : Scale) (i : Axis) :
    Flux.rowWave S M q.h (q.wave U V) i - (q.h:ℂ) • q.rows i =
      q.mode (∑ j, q.error S U V i j) := by
  funext z x
  simp only [Flux.rowWave,q.parts hv hm hc,rows,mode,angular,Pi.mul_apply,q.distribution,
    Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_apply,Finset.sum_mul,Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp only [error,coef,trunc,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Complex.ofReal_sub,
    Complex.ofReal_mul]
  ring

end Window


end Corner.Ripple
