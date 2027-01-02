module
public import Resonant.Pencil.Factors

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


abbrev Action := ℝ → Wave → Wave

def front (M : Cylinder) : Axis → Action :=
  ![fun _ f => f,fun _ => dz,fun k f => (Complex.I * velocity M k) • f]

def back (v : Normal) (M : Cylinder) : Axis → Action :=
  ![0,0,slow v M]

def product (Z : Peel.Entries) (U : Axis → Action) (i : Axis) (n : ℕ) : Action :=
  ∑ j, fun k f => U j k f * toWave (Peel.flip (Z i j n))

def row (v : Normal) (M : Cylinder) (Z : Peel.Entries) (i : Axis) : ℕ → Action
  | 0 => product Z (front M) i 0
  | n+1 => product Z (front M) i (n+1) + product Z (back v M) i n

lemma front_ok (M : Cylinder) (i : Axis) : Acts (front M i) := by
  fin_cases i
  · exact Acts.identity
  · exact dz_acts
  exact Acts.times ((Scalar.const Complex.I).mul (velocity_ok M)) .identity

lemma back_ok (hm : ModelSmooth M) (hb : Envelope.Smooth (betaZero v M)) (i : Axis) :
    Acts (back v M i) := by
  fin_cases i
  · exact Acts.zero
  · exact Acts.zero
  exact slow_ok hm hb

lemma product_ok {V : Axis → Action} (hZ : Peel.Table S M Z) (hV : ∀ i, Acts (V i))
    (i : Axis) (n : ℕ) : Acts (product Z V i n) :=
  Acts.sum _ fun j _ => (symbol ((hZ i j).reg n)).comp (hV j)

lemma row_ok (hm : ModelSmooth M) (hb : Envelope.Smooth (betaZero v M))
    (hZ : Peel.Table S M Z) (i : Axis) (n : ℕ) : Acts (row v M Z i n) := by
  cases n with
  | zero => exact product_ok hZ (front_ok M) _ _
  | succ n =>
    exact (product_ok hZ (front_ok M) _ _).plus (product_ok hZ (back_ok hm hb) _ _)

lemma first_front (hv : Calibrated v) (hm : ModelSmooth M) (q : Window v M) (j : Axis) :
    front M j q.k (Ripple.ground v) = q.front j := by
  fin_cases j
  · rfl
  · exact slope_ground hv
  change (Complex.I * velocity M q.k) • _ = _
  rw [vel hv hm]
  rfl

lemma first_row (hv : Calibrated v) (hm : ModelSmooth M) (hZ : Peel.Table S M Z)
    (q : Window v M) (i : Axis) :
    row v M Z i 0 q.k (Ripple.ground v) = q.flow i := by
  funext z x
  rw [q.distribution]
  simp only [row,product,Finset.sum_apply,Pi.mul_apply,toWave,Peel.flip,first_front hv hm,
    fun j => (hZ i j).first]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _


end Corner.Pencil
