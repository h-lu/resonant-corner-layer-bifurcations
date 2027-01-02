module
public import Resonant.Pencil.Calculus

@[expose] public noncomputable section
namespace Corner.Pencil
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Envelope Falloff
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {F G U V : ℝ → Line} {f g w u : Wave} {v : Normal} {M : Cylinder}
  {i j n m : ℕ} {k h a t z x b C : ℝ} {l : ℤ} {A B D : ℝ → Wave}
  {d e : ℝ → ℂ} {α β : ℂ} {r : Line}
open Harmonics Ripple
variable {P Q : ℝ → Wave → Wave} {q : Window v M} {W T : ℝ → Wave}
open Strip TransportFlow
variable {S : Scale} {Z : Peel.Entries} {I J : Axis} {Y : Strip.Field}


def velocity (M : Cylinder) (k : ℝ) : ℂ := (momentum k:ℂ) * (M.ρ:ℂ)⁻¹
def slope (M : Cylinder) (k : ℝ) : ℂ := ((2:ℂ)*M.ρ*momentum k)⁻¹

lemma velocity_ok (M : Cylinder) : Scalar (velocity M) :=
  Harmonics.regular.mul (Scalar.const _)

lemma slope_ok (hm : ModelSmooth M) : Scalar (slope M) := by
  refine Scalar.inv ((Scalar.const (2*M.ρ)).mul Harmonics.regular) ?_
  intro k _
  simp [hm.1.ne',(Harmonics.positive k).ne']

lemma vel (hv : Calibrated v) (hm : ModelSmooth M) (q : Window v M) :
    velocity M q.k = (q.vel:ℂ) := by
  rw [velocity,momentum,ite_eq_left (q.lower hv),q.k_eq,Complex.ofReal_mul]
  have h₀ : (M.ρ:ℂ) ≠ 0 := by exact_mod_cast hm.1.ne'
  field_simp

lemma bend (hv : Calibrated v) (ht : q.t = 1) : slope M q.k = (q.ratio:ℂ) := by
  rw [slope,momentum,ite_eq_left (q.lower hv),Window.ratio,ht]
  simp

def slow (v : Normal) (M : Cylinder) (k : ℝ) (f : Wave) :=
  dx f + (Complex.I * slope M k) • (f * Amplitude.color (Ripple.drift v M))

def transport (v : Normal) (M : Cylinder) (k : ℝ) (f : Wave) :=
  (-(2*Complex.I*M.ρ^2) * velocity M k) • slow v M k f -
    (avg (betaZero v M):ℂ) • f

def quadratic (v : Normal) (M : Cylinder) (k : ℝ) (f : Wave) :=
  (-(M.ρ:ℂ)^2) • slow v M k (slow v M k f)

lemma slow_ok (hm : ModelSmooth M) (hb : Envelope.Smooth (betaZero v M)) :
    Acts (slow v M) :=
  dx_acts.plus (.times ((Scalar.const _).mul (slope_ok hm)) (color (smooth_drift hb)))

lemma transport_ok (hm : ModelSmooth M) (hb : Envelope.Smooth (betaZero v M)) :
    Acts (transport v M) :=
  (Acts.times ((Scalar.const _).mul (velocity_ok M)) (slow_ok hm hb)).minus
    (.times (Scalar.const _) .identity)

lemma quadratic_ok (hm : ModelSmooth M) (hb : Envelope.Smooth (betaZero v M)) :
    Acts (quadratic v M) :=
  Acts.times (Scalar.const _) ((slow_ok hm hb).comp (slow_ok hm hb))

lemma slow_eq (hv : Calibrated v) (ht : q.t = 1) : slow v M q.k = q.slow := by
  funext f
  rw [slow,bend hv ht]
  rfl

lemma transport_eq (hv : Calibrated v) (hm : ModelSmooth M) (ht : q.t = 1) :
    transport v M q.k = q.transfer := by
  funext f
  rw [transport,vel hv hm,slow_eq hv ht,Window.transfer,ht]
  simp


end Corner.Pencil
