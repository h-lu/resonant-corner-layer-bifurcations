module
public import Resonant.Band.Values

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


def main (v : Normal) (q : Point) := 2*v.lower q.p.1
def scaled (M : Cylinder) (q : Point) := M.a q.p.2 ^ 2 * pot M q.h q.p

def Tube (v : Normal) (M : Cylinder) :=
  (fun q => scaled M q - main v q) =O[limit] T

lemma main_bound (hv : Calibrated v) : main v =O[limit] W := by
  obtain ⟨C,hC,hh⟩ := hv.lower.2.2
  apply IsBigO.of_bound (2*(1+C))
  filter_upwards with q
  have hu := hh q.p.1
  have hz : |v.lower q.p.1| ≤ C + |q.p.1| := by
    simpa using (abs_add_le (v.lower q.p.1 - |q.p.1|) |q.p.1|).trans (add_le_add hu le_rfl)
  rw [main,Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),
    Real.norm_eq_abs,abs_of_pos (zero_lt_one.trans_le (one_W q))]
  linarith only [hz,zW q,le_mul_of_one_le_right hC.le (one_W q)]

lemma v_eq (H : Strip.Frame M) (q : Point) : fV M q.h q.p = zz M (loc q)*scaled M q := by
  rw [zz,b_eq,scaled,fV]
  have hp := (H.pos q.p.2).ne'
  change _ = (valB M q.h q.p / M.a q.p.2)^2 * _
  field_simp

lemma Tube.diff (hv : Calibrated v) (H : Strip.Frame M) (hm : Tube v M) :
    (fun q => fV M q.h q.p - main v q) =O[limit] T := by
  have hf : (fun q => zz M (loc q) * (scaled M q - main v q)) =O[limit] T :=
    ((zz_smooth H).bounded.mul hm).congr_right (fun _ => one_mul _)
  have hg : (fun q => (zz M (loc q)-1) * main v q) =O[limit] T :=
    ((zz_diff H).mul (main_bound hv)).congr_right (fun _ => by unfold E T rate W; ring)
  refine (hf.add hg).congr_left fun q => ?_
  rw [v_eq H]
  ring


end Corner.Band
