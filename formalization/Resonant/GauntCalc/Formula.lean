module
public import Resonant.GauntCalc.Balance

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


lemma interior (hN : 3 ≤ N) (hw : w ∈ sphere N)
    (h₁ : tri w (j+k) (i+1+k) (i+1+j) = closedForm N (i+1) j k)
    (h₂ : tri w (j+(k+1)) (i+1+(k+1)) (i+1+j) = closedForm N (i+1) j (k+1))
    (h₃ : tri w (j+1+k) (i+k) (i+(j+1)) = closedForm N i (j+1) k) :
    tri w (j+1+(k+1)) (i+(k+1)) (i+(j+1)) = closedForm N i (j+1) (k+1) := by
  have ha := step (by omega) hw (j+k) (i+k+1) (i+j+1)
  have hb := step (by omega) hw (i+k) (j+k+1) (i+j+1)
  rw [show i+1+j = i+j+1 by omega,show i+1+k = i+k+1 by omega] at h₁
  rw [show i+1+j = i+j+1 by omega,show i+1+(k+1) = i+k+2 by omega,← Nat.add_assoc] at h₂
  rw [show j+1+k = j+k+1 by omega,← Nat.add_assoc] at h₃
  rw [show j+1+(k+1) = j+k+2 by omega,← Nat.add_assoc,← Nat.add_assoc]
  rw [Nat.cast_add,h₁] at ha
  rw [Nat.cast_add,swap_lin,swap12 w (i+k+2),swap12 w (i+k),h₂,h₃] at hb
  have := param_pos hN
  apply mul_left_cancel₀ (show (i+k+1+parameter N)*(j+k+2:ℝ) ≠ 0 by positivity)
  linear_combination -(i+k+1+parameter N)*ha + (j+k+1+parameter N)*hb - form_rule hN i j k

lemma formula (hN : 3 ≤ N) (hw : w ∈ sphere N) (i j k : ℕ) :
    tri w (j+k) (i+k) (i+j) = closedForm N i j k := by
  induction j generalizing i k with
  | zero => simpa using edge hN hw i k
  | succ j ih =>
    induction k with
    | zero =>
      rw [Nat.add_zero (j+1),Nat.add_zero i,swap23,edge hN hw]
      simp [closedForm,weight]
    | succ k hk => exact interior hN hw (ih (i+1) k) (ih (i+1) (k+1)) hk


end Corner.GauntCalc
