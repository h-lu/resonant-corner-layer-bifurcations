module
public import Resonant.GauntCalc.Recurrence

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

lemma lead (hN : 3 ≤ N) (hw : w ∈ sphere N) (i j k : ℕ)
    (hl : ∀ m, m+1 = i → tri w m j k = 0) :
    2*(i+parameter N)*lin w i j k = (i+1:ℝ)*tri w (i+1) j k := by
  cases i with
  | zero => simpa using start w j k
  | succ i =>
    have ht := step (by omega) hw i j k
    rw [hl i rfl,mul_zero,add_zero] at ht
    rw [Nat.cast_succ,show (i:ℝ)+1+1 = i+2 by ring]
    exact ht

lemma outside (hN : 3 ≤ N) (hw : w ∈ sphere N) (hj : i+k < j) : tri w i j k = 0 := by
  induction i using Nat.strong_induction_on generalizing j with
  | ind i ih =>
    cases i with
    | zero =>
      rw [tri_zero]
      exact (solid w j).orthogonal (solid w k) (by omega) (by omega)
    | succ i =>
      obtain _|j := j
      · omega
      have h₁ := step (by omega) hw j i k
      rw [swap12 w (j+2) i,swap12 w j i,ih i (by omega) (by omega),
        ih i (by omega) (by omega),mul_zero,mul_zero,add_zero] at h₁
      have hp := param_pos hN
      have hs := (mul_eq_zero.mp h₁).resolve_left (by positivity)
      have h₂ := lead hN hw i (j+1) k (fun m he => ih m (by omega) (by omega))
      rw [swap_lin,hs,mul_zero] at h₂
      exact (mul_eq_zero.mp h₂.symm).resolve_left (by positivity)

lemma edge_rule (hN : 3 ≤ N) (hw : w ∈ sphere N) (i k : ℕ) :
    (i+k+1+parameter N)*(k+1:ℝ)*tri w (k+1) (i+k+1) i =
      (k+parameter N)*(i+k+2*parameter N)*tri w k (i+k) i := by
  have h₁ := lead hN hw k (i+k+1) i (fun m he => outside hN hw (by omega))
  have h₂ := step (by omega) hw (i+k) k i
  rw [swap12 w (i+k+2) k,swap12 w (i+k) k,outside hN hw (show k+i < i+k+2 by omega),
    mul_zero,zero_add,swap_lin,Nat.cast_add] at h₂
  linear_combination -(i+k+1+parameter N)*h₁ + (k+parameter N)*h₂

end Corner.GauntCalc
