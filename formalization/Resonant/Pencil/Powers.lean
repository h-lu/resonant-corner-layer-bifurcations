module
public import Resonant.Pencil.Rows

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


def divisor (M : Cylinder) (k : ℝ) (G : Axis → Wave) : Wave :=
  G 0 - dz (G 1) - (Complex.I * velocity M k) • G 2

def main (v : Normal) (M : Cylinder) (Z : Peel.Entries) (n : ℕ) (k : ℝ) (f : Wave) :=
  divisor M k (fun i => row v M Z i n k f)

def rear (v : Normal) (M : Cylinder) (Z : Peel.Entries) (n : ℕ) (k : ℝ) (f : Wave) :=
  slow v M k (row v M Z 2 n k f)

def free (v : Normal) (M : Cylinder) : ℕ → Action
  | 0 => transport v M
  | 1 => quadratic v M
  | _+2 => 0

def powers (v : Normal) (M : Cylinder) (Z : Peel.Entries) : RaySeries.Powers
  | 0 => free v M 0 + main v M Z 0
  | n+1 => free v M (n+1) + main v M Z (n+1) - rear v M Z n

lemma main_ok (hm : ModelSmooth M) (hb : Envelope.Smooth (betaZero v M))
    (hZ : Peel.Table S M Z) (n : ℕ) : Acts (main v M Z n) :=
  ((row_ok hm hb hZ 0 n).minus (dz_acts.comp (row_ok hm hb hZ 1 n))).minus
    (.times ((Scalar.const Complex.I).mul (velocity_ok M)) (row_ok hm hb hZ 2 n))

lemma rear_ok (hm : ModelSmooth M) (hb : Envelope.Smooth (betaZero v M))
    (hZ : Peel.Table S M Z) (n : ℕ) : Acts (rear v M Z n) :=
  (slow_ok hm hb).comp (row_ok hm hb hZ 2 n)

lemma free_ok (hm : ModelSmooth M) (hb : Envelope.Smooth (betaZero v M)) (n : ℕ) :
    Acts (free v M n) := by
  match n with
  | 0 => exact transport_ok hm hb
  | 1 => exact quadratic_ok hm hb
  | _+2 => exact Acts.zero

lemma powers_ok (hm : ModelSmooth M) (hb : Envelope.Smooth (betaZero v M))
    (hZ : Peel.Table S M Z) (n : ℕ) : Acts (powers v M Z n) := by
  cases n with
  | zero => exact (free_ok hm hb _).plus (main_ok hm hb hZ _)
  | succ n => exact ((free_ok hm hb _).plus (main_ok hm hb hZ _)).minus (rear_ok hm hb hZ _)

lemma div_eq (hv : Calibrated v) (hm : ModelSmooth M) (q : Window v M) :
    divisor M q.k = q.divisor := by
  funext G
  rw [divisor,vel hv hm]
  rfl

lemma first_power (hv : Calibrated v) (hm : ModelSmooth M) (hZ : Peel.Table S M Z)
    (ht : q.t = 1) :
    powers v M Z 0 q.k (Ripple.ground v) = q.transfer (Ripple.ground v) + q.divisor q.flow := by
  simp only [powers,free,Pi.add_apply,transport_eq hv hm ht,main,div_eq hv hm,first_row hv hm hZ]


end Corner.Pencil
