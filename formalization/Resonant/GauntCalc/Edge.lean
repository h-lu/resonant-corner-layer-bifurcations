module
public import Resonant.GauntCalc.Support

@[expose] public noncomputable section
namespace Corner.GauntCalc
open Set Filter Topology Metric MeasureTheory
open scoped Classical ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 300000
variable {N l k n : ℕ} {v : Normal} {d e : Data N} {x y z : E N} {p q : Field N}
  {U R V : Family N} {a b c h r s t L A I : ℝ} {χ : Line} {H : ℕ → ℝ}
open Harmonic ShellPolar
variable {w : E N} {m i j : ℕ} {F G : Field N}


def weight (N : ℕ) : ℕ → ℝ
  | 0 => 1
  | i+1 => ((i+parameter N)/(i+1:ℝ))*weight N i

def total (N : ℕ) : ℕ → ℝ
  | 0 => 1
  | i+1 => ((i+2*parameter N)/(i+1+parameter N))*total N i

def closedForm (N i j k : ℕ) : ℝ :=
  mass N * total N (i+j+k) * weight N i * weight N j * weight N k

lemma weight_pos (hN : 3 ≤ N) (i : ℕ) : 0 < weight N i := by
  have := param_pos hN
  induction i with
  | zero => simp [weight]
  | succ i ih => rw [weight]; positivity

lemma total_pos (hN : 3 ≤ N) (i : ℕ) : 0 < total N i := by
  have := param_pos hN
  induction i with
  | zero => simp [total]
  | succ i ih => rw [total]; positivity

lemma edge_next (hN : 3 ≤ N) (hw : w ∈ sphere N)
    (he : tri w k (i+k) i = closedForm N i 0 k) :
    tri w (k+1) (i+(k+1)) i = closedForm N i 0 (k+1) := by
  have := param_pos hN
  rw [← Nat.add_assoc]
  apply mul_left_cancel₀ (show (i+k+1+parameter N)*(k+1:ℝ) ≠ 0 by positivity)
  rw [edge_rule hN hw,he]
  simp only [closedForm,Nat.add_zero]
  rw [← Nat.add_assoc,total,Nat.cast_add,weight.eq_2 N k]
  field_simp

lemma square (hN : 3 ≤ N) (hw : w ∈ sphere N) (k : ℕ) :
    tri w 0 k k = mass N * total N k * weight N k := by
  induction k with
  | zero => simp [tri,gegen,mass,total,weight]
  | succ k ih =>
    have he := edge_next (i := 0) (k := k) hN hw (by
      rw [Nat.zero_add,swap23,swap12,ih]
      simp [closedForm,weight])
    rw [Nat.zero_add,swap23,swap12] at he
    simpa [closedForm,weight] using he

lemma edge (hN : 3 ≤ N) (hw : w ∈ sphere N) (i k : ℕ) :
    tri w k (i+k) i = closedForm N i 0 k := by
  induction k with
  | zero =>
    rw [Nat.add_zero,square hN hw]
    simp [closedForm,weight]
  | succ k ih => exact edge_next hN hw ih


end Corner.GauntCalc
