module
public import Resonant.Harmonic.Power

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

def angle (p : Field N) : Field N := fun x => p (direction x)

lemma angle_radial (hx : x ∈ sphere N) (ht : 0 < t) : angle p (t • x) = p x := by
  rw [angle,direction,norm_smul,unit_iff.mp hx,mul_one,Real.norm_of_nonneg ht.le,inv_smul_smul₀ ht.ne']

lemma Solid.angle_smooth (hp : Solid l p) (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (angle p) x :=
  hp.reg.contDiffAt.comp x (((contDiffAt_id.norm ℝ hx).inv (norm_ne_zero_iff.mpr hx)).smul
    contDiffAt_id)

lemma Solid.decompose (hp : Solid l p) (hx : x ≠ 0) :
    p =ᶠ[𝓝 x] fun x => power l x * angle p x := by
  filter_upwards [eventually_ne_nhds hx] with y hy
  exact (congrArg p (radial hy).symm).trans (hp.scale ‖y‖ _)

lemma Solid.radial_derivative (hp : Solid l p) (hx : x ≠ 0) :
    fderiv ℝ (angle p) x x = 0 := by
  have h₁ := (power_smooth hx l).differentiableAt (by simp)
  have h₂ := (hp.angle_smooth hx).differentiableAt (by simp)
  have he := hp.euler x
  rw [(hp.decompose hx).fderiv_eq,(hp.decompose hx).eq_of_nhds] at he
  have ht := DFunLike.congr_fun (h₁.hasFDerivAt.mul h₂.hasFDerivAt).fderiv x
  simp only [add_apply,smul_apply,smul_eq_mul,power_euler hx] at ht
  have hc : power l x * fderiv ℝ (angle p) x x = 0 := by
    change fderiv ℝ (power l * angle p) x x = ((l:ℝ) * (power l x * angle p x)) at he
    rw [ht] at he
    unfold power at he ⊢
    linarith
  exact (mul_eq_zero.mp hc).resolve_left (pow_ne_zero _ (norm_ne_zero_iff.mpr hx))

lemma power_grad (hx : x ≠ 0) (l : ℕ) :
    _root_.gradient (power l) x = (l • ‖x‖^(l-1)) • direction x := by
  apply (InnerProductSpace.toDual ℝ (E N)).injective
  have ht := (show DifferentiableAt ℝ radius x from differentiableAt_fun_id.norm ℝ hx)
  unfold power
  rw [toDual_gradient,fderiv_fun_pow _ ht,← norm_grad hx,map_smul,toDual_gradient]

lemma Solid.angle_lap (hp : Solid l p) (hx : x ≠ 0) :
    Lap (angle p) x = -(eigen N l / ‖x‖^2) * angle p x := by
  have he := hp.lap x
  rw [UC.lap_congr (hp.decompose hx),
    product_lap ((power_smooth hx l).of_le (by simp))
      ((hp.angle_smooth hx).of_le (by simp)),power_grad hx,direction,map_smul,map_smul,
    hp.radial_derivative hx,smul_zero,smul_zero,mul_zero,add_zero] at he
  have hn := norm_ne_zero_iff.mpr hx
  field_simp
  apply mul_left_cancel₀ (pow_ne_zero l hn)
  change Lap (power l) x * angle p x + ‖x‖ ^ l * Lap (angle p) x = 0 at he
  linear_combination ‖x‖^2 * he - angle p x * (power_lap hx l)

end Corner.Harmonic
