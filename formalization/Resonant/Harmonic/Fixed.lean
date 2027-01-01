module
public import Resonant.Harmonic.Gegenbauer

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

def Fixed (w : E N) (p : Field N) :=
  ∀ g : E N ≃ₗᵢ[ℝ] E N, g w = w → ∀ x, p (g x) = p x

lemma Fixed.lower (hf : Fixed w p) (hp : ContDiff ℝ ∞ p) : Fixed w (D p w) := by
  intro g hg x
  have ha := slope (hp.differentiable (by simp) (g x)) w
  have hb := slope (hp.differentiable (by simp) x) w
  have he : (fun t : ℝ => p (g x + t • w)) = fun t : ℝ => p (x + t • w) := by
    funext t
    simpa only [map_add,map_smul,hg] using hf g hg (x + t • w)
  rw [he] at ha
  exact ha.unique hb

lemma Fixed.raise (hf : Fixed w p) (hp : ContDiff ℝ ∞ p) (l : ℕ) :
    Fixed w (raiseOp l w p) := by
  intro g hg x
  have hs : axis w (g x) = axis w x := by
    unfold axis
    simpa only [hg] using g.inner_map_map w x
  rw [raiseOp,raiseOp,hf g hg,(hf.lower hp) g hg,hs,r2,g.norm_map,r2]

lemma fixed (w : E N) (l : ℕ) : Fixed w (gegen w l) := by
  induction l with
  | zero => exact fun _ _ _ => rfl
  | succ l ih => exact ih.raise (solid w l).reg l

lemma axis_identity (w x : E N) (l : ℕ) :
    2*(l+parameter N)*(axis w x * gegen w l x) =
      (l+1:ℝ) * gegen w (l+1) x + r2 x * D (gegen w l) w x := by
  rw [show gegen w (l+1) = raiseOp l w (gegen w l) from rfl,
    raiseOp,mul_div_cancel₀ _ (by positivity : (l:ℝ)+1 ≠ 0),sub_add_cancel]

lemma recurrence (hw : w ∈ sphere N) (hx : x ∈ sphere N) (l : ℕ) :
    2*(l+1+parameter N)*(axis w x * gegen w (l+1) x) =
      (l+2:ℝ) * gegen w (l+2) x + (l+2*parameter N) * gegen w l x := by
  have he := axis_identity w x (l+1)
  rw [r2,unit_iff.mp hx,one_pow,one_mul,lower hw,Pi.smul_apply,smul_eq_mul,Nat.cast_succ] at he
  rw [show (l:ℝ)+1+1 = l+2 by ring] at he
  exact he

end Corner.Harmonic
