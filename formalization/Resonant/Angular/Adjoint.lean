module
public import Resonant.Angular.Pair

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

lemma axis_move (p q : Field N) (w : E N) : br (axis w * p) q = br (axis w * q) p := by
  rw [br,br,mul_right_comm]

lemma axis_decomp (p : Field N) (w : E N) (l : ℕ) :
    EqOn ((2*(l+parameter N)) • (axis w * p))
      (((l:ℝ)+1) • raiseOp l w p + D p w) (sphere N) := by
  intro x hx
  simp only [Pi.smul_apply,Pi.mul_apply,smul_eq_mul,Pi.add_apply,raiseOp,r2,
    unit_iff.mp hx,one_pow,one_mul,mul_div_cancel₀ _ (by positivity : (l:ℝ)+1 ≠ 0),sub_add_cancel]

lemma axis_br (hN : 2 ≤ N) (hp : Solid l p) (hf : Continuous f) (w : E N) :
    2*(l+parameter N)*br (axis w * p) f =
      (l+1:ℝ)*br (raiseOp l w p) f + br (D p w) f := by
  have hc : Continuous (D p w) := continuous_iff_continuousAt.mpr
    (fun _ => (Zoom.D_inf hp.reg.contDiffAt _).continuousAt)
  rw [← br_smul,br_congr _ _ _ (axis_decomp p w l),br_add hN
    (show Continuous (((l:ℝ)+1) • raiseOp l w p) from continuous_const.smul (hp.raise w).reg.continuous) hc hf,br_smul]

lemma adjoint (hN : 2 ≤ N) (hp : Solid l p) (hq : Solid (l+1) q) (w : E N) :
    (l+1+parameter N)*(l+1:ℝ) * br (raiseOp l w p) q = (l+parameter N)*br (D q w) p := by
  have h₁ := axis_br hN hp hq.reg.continuous w
  have h₂ := axis_br hN hq hp.reg.continuous w
  have hd : br (D p w) q = 0 := by
    cases l with
    | zero => rw [hp.deriv_cst,br_zero]
    | succ l => exact (hp.lower w).orthogonal hq hN (by omega)
  rw [hd,add_zero] at h₁
  rw [show br (raiseOp (l+1) w q) p = 0 from (hq.raise w).orthogonal hp hN (by omega),
    mul_zero,zero_add,Nat.cast_succ,axis_move] at h₂
  linear_combination -(l+1+parameter N)*h₁ + (l+parameter N)*h₂

lemma lower_orth (hN : 3 ≤ N) (hp : Solid (l+1) p)
    (ho : br (gegen w (l+1)) p = 0) : br (gegen w l) (D p w) = 0 := by
  have h := adjoint (by omega) (solid w l) hp w
  rw [← gegen.eq_2,ho,mul_zero] at h
  have := param_pos hN
  rw [br_comm]
  exact (mul_eq_zero.mp h.symm).resolve_left (by positivity)


end Corner.Angular
