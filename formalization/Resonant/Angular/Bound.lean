module
public import Resonant.Angular.Form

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

lemma J_bound (hN : 3 ≤ N) (hp : Solid (l+1) p) (w : E N) (hb : 0 ≤ b)
    (ht : (l+1:ℝ)*br (D (raiseOp l w (D p w)) w) (D p w) ≤ b * br (D p w) (D p w)) :
    J w l p p ≤ b * br p p := by
  have ha := param_pos hN
  rcases (J_nonneg hN hp w).eq_or_lt with hz|hz
  · rw [← hz]
    exact mul_nonneg hb (br_nonneg _)
  have hd := hp.lower w
  have hr := hd.raise w
  have haux : (l+1:ℝ)^2 * br (raiseOp l w (D p w)) (raiseOp l w (D p w)) ≤ b * J w l p p := by
    apply le_of_mul_le_mul_left _ (show 0 < l+1+parameter N by positivity)
    rw [show ∀ x : ℝ, (l+1+parameter N)*((l+1:ℝ)^2*x) =
      (l+1:ℝ)*((l+1+parameter N)*(l+1:ℝ)*x) from fun x => by ring,
      adjoint (by omega) hd hr,mul_left_comm (l+1+parameter N) b,J_deriv (by omega) hp hp,
      mul_left_comm (l+1:ℝ) (l+parameter N),mul_left_comm b (l+parameter N)]
    exact mul_le_mul_of_nonneg_left ht (by positivity)
  apply le_of_mul_le_mul_left _ hz
  rw [← sq,← mul_assoc,mul_comm (J w l p p) b]
  apply le_trans _ (mul_le_mul_of_nonneg_right haux (br_nonneg p))
  rw [J,mul_pow,mul_assoc]
  exact mul_le_mul_of_nonneg_left (br_cauchy (by omega) hr.reg.continuous hp.reg.continuous)
    (sq_nonneg _)

lemma J_gap (hN : 3 ≤ N) (hw : w ∈ sphere N) (hp : Solid (l+1) p)
    (ho : br (gegen w (l+1)) p = 0) :
    J w l p p ≤ (top N l - 2*parameter N) * br p p := by
  induction l generalizing p with
  | zero =>
    have hz : D p w = D p w 0 • gegen w 0 := by
      funext x
      rw [gegen.eq_1,Pi.smul_apply,smul_eq_mul,mul_one]
      exact (hp.lower w).constant
    have ht := J_deriv (by omega) hp hp w
    have hd : br (D p w) (D p w) = 0 := by
      conv_lhs => lhs; rw [hz]
      rw [br_smul,lower_orth hN hp ho,mul_zero]
    rw [hd,mul_zero] at ht
    have := param_pos hN
    rw [(mul_eq_zero.mp ht).resolve_left (by positivity)]
    simp [top]
  | succ l ih =>
    have ha := param_pos hN
    apply J_bound hN hp w
    · unfold top
      push_cast
      nlinarith [Nat.cast_nonneg (α := ℝ) l]
    have hd := hp.lower w
    have h := ih hd (lower_orth hN hp ho)
    rw [Nat.cast_succ,show (l:ℝ)+1+1=l+2 by ring,J_up (by omega) hw hd hd.reg.continuous]
    rw [show top N (l+1) = top N l + 2*(l+1+parameter N) by unfold top; push_cast; ring]
    linear_combination h


end Corner.Angular
