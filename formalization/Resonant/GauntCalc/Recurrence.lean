module
public import Resonant.Harmonic.Uniqueness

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

def tri (w : E N) (i j k : ℕ) :=
  avg (fun x => gegen w i x * gegen w j x * gegen w k x)

def lin (w : E N) (i j k : ℕ) :=
  avg (fun x => axis w x * gegen w i x * gegen w j x * gegen w k x)

lemma swap12 (w : E N) (i j k : ℕ) : tri w i j k = tri w j i k := by
  unfold tri
  congr 1; funext x; ring

lemma swap23 (w : E N) (i j k : ℕ) : tri w i j k = tri w i k j := by
  unfold tri
  congr 1; funext x; ring

lemma swap_lin (w : E N) (i j k : ℕ) : lin w i j k = lin w j i k := by
  unfold lin
  congr 1; funext x; ring

lemma tri_zero (w : E N) (i j : ℕ) :
    tri w 0 i j = avg (gegen w i * gegen w j) := by
  simp only [tri,gegen,one_mul,Pi.mul_def]

lemma tri_int (hN : 2 ≤ N) (w : E N) (i j k : ℕ) :
    IntegrableOn (fun x => gegen w i x * gegen w j x * gegen w k x) (sphere N) (area N) := by
  have := ShellPolar.finite hN
  have hc := (((solid w i).reg.continuous.mul (solid w j).reg.continuous).mul
    (solid w k).reg.continuous).continuousOn (s := sphere N)
  have hh := hc.integrableOn_compact (μ := (area N).restrict (sphere N)) compact
  rw [IntegrableOn,Measure.restrict_restrict_of_subset Subset.rfl] at hh
  exact hh

lemma start (w : E N) (j k : ℕ) :
    2*parameter N * lin w 0 j k = tri w 1 j k := by
  rw [lin,tri,avg,avg,← integral_const_mul]
  apply setIntegral_congr_fun measurable
  intro x _
  have he := axis_identity w x 0
  rw [(solid w 0).deriv_cst,Pi.zero_apply,mul_zero,add_zero,
    Nat.cast_zero,zero_add,zero_add,one_mul,Nat.zero_add] at he
  dsimp only
  rw [← he]
  ring

lemma step (hN : 2 ≤ N) (hw : w ∈ sphere N) (i j k : ℕ) :
    2*(i+1+parameter N) * lin w (i+1) j k =
      (i+2:ℝ)*tri w (i+2) j k + (i+2*parameter N)*tri w i j k := by
  rw [lin,tri,tri,avg,avg,avg,← integral_const_mul,← integral_const_mul,← integral_const_mul,
    ← integral_add ((tri_int hN w (i+2) j k).const_mul _) ((tri_int hN w i j k).const_mul _)]
  apply setIntegral_congr_fun measurable
  intro x hx
  linear_combination (gegen w j x * gegen w k x) * recurrence hw hx i

end Corner.GauntCalc
