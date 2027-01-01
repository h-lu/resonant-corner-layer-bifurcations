module
public import Resonant.Angular.Adjoint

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

/-- The degree is l+1, and this form has top eigenvalue top N l. -/
def J (w : E N) (l : ℕ) (p q : Field N) : ℝ :=
  (l+1:ℝ)*br (raiseOp l w (D p w)) q

def top (N l : ℕ) : ℝ := (l+1:ℝ)*(l+2*parameter N)

lemma J_deriv (hN : 2 ≤ N) (hp : Solid (l+1) p) (hq : Solid (l+1) q) (w : E N) :
    (l+1+parameter N)*J w l p q = (l+parameter N)*br (D q w) (D p w) := by
  rw [J,← mul_assoc,adjoint hN (hp.lower w) hq]

lemma J_nonneg (hN : 3 ≤ N) (hp : Solid (l+1) p) (w : E N) : 0 ≤ J w l p p := by
  have := param_pos hN
  apply nonneg_of_mul_nonneg_right _ (show 0 < l+1+parameter N by positivity)
  rw [J_deriv (by omega) hp hp]
  exact mul_nonneg (by positivity) (br_nonneg _)

lemma J_top (hw : w ∈ sphere N) (l : ℕ) (q : Field N) :
    J w l (gegen w (l+1)) q = top N l * br (gegen w (l+1)) q := by
  rw [J,lower hw,raise_smul,br_smul,← gegen.eq_2,top,mul_assoc]

lemma J_up (hN : 2 ≤ N) (hw : w ∈ sphere N) (hp : Solid (l+1) p) (hq : Continuous q) :
    (l+2:ℝ)*br (D (raiseOp (l+1) w p) w) q =
      2*(l+1+parameter N)*br p q + J w l p q := by
  have he : ((l:ℝ)+2) • D (raiseOp (l+1) w p) w =
      (2*(l+1+parameter N)) • p + ((l:ℝ)+1) • raiseOp l w (D p w) := by
    funext x
    exact hp.deriv_raise_succ hw x
  have hc : Continuous ((2*(l+1+parameter N)) • p) := continuous_const.smul hp.reg.continuous
  have hd : Continuous (((l:ℝ)+1) • raiseOp l w (D p w)) :=
    continuous_const.smul ((hp.lower w).raise w).reg.continuous
  rw [← br_smul,he,br_add hN hc hd hq,br_smul,br_smul,J]


end Corner.Angular
