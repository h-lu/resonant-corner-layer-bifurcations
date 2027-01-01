module
public import Resonant.Harmonic.Raise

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

lemma slope (hp : DifferentiableAt ℝ p x) (w : E N) :
    HasDerivAt (fun t : ℝ => p (x+t • w)) (D p w x) 0 := by
  have hc : HasDerivAt (fun t : ℝ => x+t • w) w 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const w).const_add x
  have h : HasFDerivAt p (fderiv ℝ p x) (x+(0:ℝ) • w) := by simpa using hp.hasFDerivAt
  exact h.comp_hasDerivAt 0 hc

lemma axis_unit (hw : w ∈ sphere N) : axis w w = 1 := by
  simp [axis,unit_iff.mp hw]

lemma Solid.deriv_raise (hp : Solid l p) (hw : w ∈ sphere N) (x : E N) :
    (l+1:ℝ) * D (raiseOp l w p) w x =
      2*(l+parameter N)*p x + 2*((l:ℝ)+parameter N-1)*axis w x*D p w x -
      r2 x * D (D p w) w x := by
  have ha := slope ((axis_reg w).differentiable (by simp) x) w
  rw [D_grad,axis_grad,show inner ℝ w w = 1 from axis_unit hw] at ha
  have hb := slope (r2_reg.differentiable (by simp) x) w
  rw [D_grad,r2_grad,real_inner_smul_left,real_inner_comm] at hb
  have hc := slope (hp.reg.differentiable (by simp) x) w
  have hd := slope ((Zoom.D_inf hp.reg.contDiffAt w).differentiableAt (by simp) (x := x)) w
  have ht := (((ha.mul hc).const_mul (2*(l+parameter N))).sub (hb.mul hd)).div_const ((l:ℝ)+1)
  have he := (slope ((raise_smooth hp.reg l w).differentiable (by simp) x) w).unique ht
  simp only [zero_smul,add_zero] at he
  rw [he,mul_div_cancel₀ _ (by positivity : (l:ℝ)+1 ≠ 0)]
  unfold axis
  ring

lemma Solid.deriv_raise_succ (hp : Solid (l+1) p) (hw : w ∈ sphere N) (x : E N) :
    (l+2:ℝ) * D (raiseOp (l+1) w p) w x =
      2*(l+1+parameter N)*p x + (l+1:ℝ)*raiseOp l w (D p w) x := by
  have h := hp.deriv_raise hw x
  push_cast at h
  conv_rhs => rw [raiseOp,mul_div_cancel₀ _ (by positivity : (l:ℝ)+1 ≠ 0)]
  linear_combination h

end Corner.Harmonic
