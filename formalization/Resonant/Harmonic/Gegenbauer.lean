module
public import Resonant.Harmonic.AxisDerivative

@[expose] public noncomputable section
namespace Corner.Harmonic
open Set Filter Topology Metric MeasureTheory
open scoped Classical ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 300000
variable {N l k n : ℕ} {v : Normal} {d e : Data N} {x y z : E N} {p q : Field N}
  {U R V : Family N} {a b c h r s t L A I : ℝ} {χ : Line} {H : ℕ → ℝ}
open Shell
variable {g : E N ≃ₗᵢ[ℝ] E N} {u f : Field N} {B θ : ℝ} {M : ℕ}
open Physical Outside
variable {i j : Fin N} {F : E N →ₗ[ℝ] E N}
open Flatten
variable {m j₀ : ℕ} {w v₀ e₀ : E N} {F₀ G₀ : Field N}

lemma deriv_smul (a : ℝ) (p : Field N) (w : E N) : D (a • p) w = a • D p w := by
  funext x
  simp [D,fderiv_const_smul_field]

lemma raise_smul (a : ℝ) (l : ℕ) (w : E N) (p : Field N) :
    raiseOp l w (a • p) = a • raiseOp l w p := by
  funext x
  simp only [raiseOp,deriv_smul,Pi.smul_apply,smul_eq_mul]
  ring

/-- The solid Gegenbauer harmonic, with axis w of norm one. -/
def gegen (w : E N) : ℕ → Field N
  | 0 => fun _ => 1
  | l+1 => raiseOp l w (gegen w l)

lemma solid (w : E N) (l : ℕ) : Solid l (gegen w l) := by
  induction l with
  | zero => exact Solid.cst 1
  | succ l ih => exact ih.raise w

lemma lower (hw : w ∈ sphere N) (l : ℕ) :
    D (gegen w (l+1)) w = (l + 2*parameter N) • gegen w l := by
  induction l with
  | zero =>
    funext x
    have he := (solid w 0).deriv_raise hw x
    rw [(solid w 0).deriv_cst] at he
    have hz : D (0 : Field N) w x = 0 := by simp [D]
    rw [hz] at he
    rw [Pi.smul_apply,smul_eq_mul]
    simpa only [Nat.cast_zero,zero_add,one_mul,Pi.zero_apply,mul_zero,add_zero,sub_zero] using! he
  | succ l ih =>
    funext x
    have he := (solid w (l+1)).deriv_raise_succ hw x
    rw [ih,raise_smul,show raiseOp l w (gegen w l) = gegen w (l+1) from rfl,Pi.smul_apply,smul_eq_mul] at he
    rw [gegen,Pi.smul_apply,smul_eq_mul,Nat.cast_succ]
    apply mul_left_cancel₀ (by positivity : (l:ℝ)+2 ≠ 0)
    linear_combination he

lemma north (hw : w ∈ sphere N) (l : ℕ) :
    (l+1:ℝ)*gegen w (l+1) w = (l+2*parameter N)*gegen w l w := by
  have he := (solid w (l+1)).euler w
  change D (gegen w (l+1)) w w = _ at he
  rw [lower hw,Pi.smul_apply,smul_eq_mul,Nat.cast_succ] at he
  exact he.symm

lemma north_pos (hN : 3 ≤ N) (hw : w ∈ sphere N) (l : ℕ) : 0 < gegen w l w := by
  induction l with
  | zero => exact zero_lt_one
  | succ l ih =>
    have hp := param_pos hN
    apply pos_of_mul_pos_right _ (by positivity : 0 ≤ (l:ℝ)+1)
    rw [north hw]
    positivity

end Corner.Harmonic
