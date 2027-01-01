module
public import Resonant.Band.Potential

@[expose] public noncomputable section
namespace Corner.Band
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Meridian
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {f g w : Wave} {a b x y h c r t C A B ε δ ρ η : ℝ} {n m j i : ℕ}
variable {S : Scale} {P : Strip.Bound S M h} {u : Wave} {l k : ℕ}
open Centers Quartic
variable {σ τ : Bool}
variable {p q : ℝ} {s : ℂ}
variable {e d ξ ζ : Wave} {α β γ μ : ℂ}
variable {R : ℝ} {z : ℝ}
open Strip Trial
variable {F G : Strip.Field} {I J₀ : Axis} {p₀ : Plane}
open Asymptotics FlatForm
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]


def Close (F : Point → ℝ) (a : ℝ) := (fun q => F q - a) =O[limit] T

variable {U V : Point → ℝ}

lemma Close.const (a : ℝ) : Close (fun _ => a) a := isBigO_refl_left T limit
lemma Close.zero (hu : U =O[limit] T) : Close U 0 := hu.congr_left (by simp)
lemma Close.bdd (hu : Close U a) : U =O[limit] fun _ => (1:ℝ) :=
  ((hu.trans t1).congr_of_sub).mpr (isBigO_const_one ℝ a limit)

lemma Close.mul (hu : Close U a) (hv : Close V b) :
    Close (fun q => U q * V q) (a*b) := by
  have he := (IsBigO.mul hu hv.bdd).congr_right (g₂ := T) (fun q => mul_one _)
  refine (he.add (hv.const_mul_left a)).congr_left fun q => ?_
  ring

def nx (M : Cylinder) (q : Point) : Row :=
  ![-(q.h*rateX M q.h q.p),-(q.h*Strip.drift M q.p),1]

lemma normal_row (H : Strip.Frame M) (i : Axis) :
    Close (fun q => dZ M q.h q.p i) (Strip.normal i) := by
  fin_cases i
  · apply Close.zero
    exact (((rate_z H).trans (he.trans et)).const_mul_left (-1)).congr_left (fun _ => neg_one_mul _)
  · exact Close.const 1
  · exact Close.const 0

lemma tangent_row (H : Strip.Frame M) (i : Axis) :
    Close (fun q => nx M q i) (tangent i) := by
  fin_cases i
  · apply Close.zero
    exact (((rate_x H).trans et).const_mul_left (-1)).congr_left (fun _ => neg_one_mul _)
  · apply Close.zero
    exact (((drift_h H).trans et).const_mul_left (-1)).congr_left (fun _ => neg_one_mul _)
  · exact Close.const 1

def change (v : Normal) (M : Cylinder) (q : Point) (i j : Axis) :=
  outer (zz M (loc q)) (dZ M q.h q.p) i j - outer 1 Strip.normal i j +
    (outer (xx M (loc q)) (nx M q) i j - outer (M.ρ^2) tangent i j) +
    (outer (fV M q.h q.p) val i j - outer (main v q) val i j)



lemma Tube.change_bound (hv : Calibrated v) (H : Strip.Frame M) (ht : Tube v M) (i j : Axis) :
    (fun q => change v M q i j) =O[limit] T := by
  have hz : Close (fun q => zz M (loc q)) 1 := (zz_diff H).trans et
  have hx : Close (fun q => xx M (loc q)) (M.ρ^2) := (xx_diff H).trans et
  have ha := (hz.mul (normal_row H i)).mul (normal_row H j)
  have hb := (hx.mul (tangent_row H i)).mul (tangent_row H j)
  have hd := (ht.diff hv H).const_mul_left (val i * val j)
  refine ((IsBigO.add ha hb).add hd).congr_left fun q => ?_
  unfold change outer
  ring


end Corner.Band
