module
public import Resonant.Angular.Bound

@[expose] public noncomputable section
namespace Corner.Angular
open Set Filter Topology Metric MeasureTheory
open scoped Classical ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 300000
variable {N l k n : ℕ} {v : Normal} {d e : Data N} {x y z : E N} {p q : Field N}
  {U R V : Family N} {a b c h r s t L A I : ℝ} {χ : Line} {H : ℕ → ℝ}
open Harmonic ShellPolar
variable {w : E N} {m i j : ℕ} {F G : Field N}

open Flatten Shell
variable {f u : Field N}

lemma axis_upper (hN : 2 ≤ N) (hw : w ∈ sphere N) (hp : Solid (l+1) p) (hq : Solid (l+1) q) :
    2*(l+2+parameter N)*((l+2:ℝ)*br (raiseOp (l+1) w p) (axis w * q)) =
      2*(l+1+parameter N)*br p q + J w l p q := by
  have h := axis_br hN (hp.raise w) hq.reg.continuous w
  rw [show br (raiseOp (l+1+1) w (raiseOp (l+1) w p)) q = 0 from
    ((hp.raise w).raise w).orthogonal hq hN (by omega),mul_zero,zero_add,Nat.cast_succ,
    Nat.cast_succ,show (l:ℝ)+1+1=l+2 by ring] at h
  rw [br_comm (raiseOp (l+1) w p),axis_move,mul_left_comm,h,J_up hN hw hp hq.reg.continuous]

lemma axis_lower (hN : 2 ≤ N) (hp : Solid (l+1) p) (hq : Solid (l+1) q) (w : E N) :
    2*(l+parameter N)*br (D p w) (axis w * q) = J w l p q := by
  have h := axis_br hN (hp.lower w) hq.reg.continuous w
  have hd : br (D (D p w) w) q = 0 := by
    cases l with
    | zero => rw [(hp.lower w).deriv_cst,br_zero]
    | succ l => exact ((hp.lower w).lower w).orthogonal hq hN (by omega)
  rw [hd,add_zero] at h
  rw [br_comm,axis_move,h,J]

lemma axis_square (hN : 3 ≤ N) (hw : w ∈ sphere N) (hp : Solid (l+1) p) (hq : Solid (l+1) q) :
    2*(l+parameter N)*(l+2+parameter N)*br (axis w * p) (axis w * q) =
      (l+parameter N)*br p q + J w l p q := by
  have h₁ := axis_br (by omega) hp ((axis_reg w).continuous.mul hq.reg.continuous) w
  rw [Nat.cast_succ,show (l:ℝ)+1+1=l+2 by ring] at h₁
  have h₂ := axis_upper (by omega) hw hp hq
  have h₃ := axis_lower (by omega) hp hq w
  have := param_pos hN
  apply mul_left_cancel₀ (show 2*(l+1+parameter N) ≠ 0 by positivity)
  linear_combination (2*(l+parameter N)*(l+2+parameter N))*h₁ +
    (l+parameter N)*h₂ + (l+2+parameter N)*h₃


end Corner.Angular
