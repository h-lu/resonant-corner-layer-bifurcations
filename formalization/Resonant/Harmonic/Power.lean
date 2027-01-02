module
public import Resonant.Harmonic.Multipliers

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

abbrev radius (x : E N) := ‖x‖
def power (l : ℕ) (x : E N) := ‖x‖^l

lemma norm_grad (hx : x ≠ 0) : _root_.gradient radius x = direction x := by
  apply (InnerProductSpace.toDual ℝ (E N)).injective
  rw [toDual_gradient]
  ext v
  exact ShellPolar.derivative_norm hx v

lemma norm_lap (hx : x ≠ 0) : ‖x‖ * Lap radius x = N - (1:ℝ) := by
  have ht := lap_square (show ContDiffAt ℝ 2 radius x from contDiffAt_id.norm ℝ hx)
  rw [show (radius * radius : Field N) = fun x => ‖x‖^2 from funext fun _ => (sq _).symm,
      Zoom.lap_norm2,norm_grad hx,unit_iff.mp (direction_mem hx)] at ht
  unfold radius at ht ⊢
  linarith

lemma power_smooth (hx : x ≠ 0) (l : ℕ) : ContDiffAt ℝ ∞ (power l) x :=
  (contDiffAt_id.norm ℝ hx).pow l

lemma power_euler (hx : x ≠ 0) (l : ℕ) :
    fderiv ℝ (power l) x x = l * (‖x‖^l) := by
  have ht := (show DifferentiableAt ℝ radius x from differentiableAt_fun_id.norm ℝ hx)
  unfold power
  rw [fderiv_fun_pow _ ht,smul_apply,smul_eq_mul,
    show fderiv ℝ radius x x = ‖x‖ by
      rw [← inner_gradient_left,norm_grad hx,direction,real_inner_smul_left,
        real_inner_self_eq_norm_mul_norm,inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr hx)]]
  cases l with
  | zero => simp
  | succ l => simp only [Nat.succ_sub_one,nsmul_eq_mul,pow_succ,radius,mul_assoc]

def eigen (N l : ℕ) : ℝ := l * ((l:ℝ)+N-2)
lemma energy (hN : 2 ≤ N) (l : ℕ) : eigen N l = AngularEnergy N l := by
  rw [eigen,AngularEnergy,Nat.cast_sub (by omega : 1 ≤ N),Nat.cast_one]
  ring

lemma power_lap (hx : x ≠ 0) (l : ℕ) :
    ‖x‖^2 * Lap (power l) x = eigen N l * ‖x‖^l := by
  induction l with
  | zero =>
    rw [show power 0 = (fun _ : E N => (1:ℝ)) from funext fun _ => pow_zero _]
    simp [Lap,InnerProductSpace.laplacian_const,eigen]
  | succ l ih =>
    have hn := norm_ne_zero_iff.mpr hx
    have hh : power (l+1) = fun x : E N => radius x * power l x := funext fun x => pow_succ' _ l
    rw [hh,product_lap (p := radius) (contDiffAt_id.norm ℝ hx) ((power_smooth hx l).of_le (by simp)),
      norm_grad hx,direction,map_smul,smul_eq_mul,power_euler hx]
    change ‖x‖^2 * (Lap radius x * ‖x‖^l + ‖x‖ * Lap (power l) x +
      2 * (‖x‖⁻¹ * (l * ‖x‖^l))) = _
    have hh₁ := norm_lap hx
    unfold eigen at *
    push_cast
    rw [pow_succ]
    linear_combination ‖x‖^(l+1) * hh₁ + ‖x‖ * ih +
      2 * l * ‖x‖^(l+1) * (mul_inv_cancel₀ hn)

end Corner.Harmonic
