module
public import Resonant.SeedSeries.Differentiate

@[expose] public noncomputable section
namespace Corner.SeedSeries
open Set Filter Topology Metric MeasureTheory
open scoped Classical ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 350000
variable {N n m k l i j : ℕ} {v : Normal} {R U : Family N} {a b c s r t h I : ℝ}
  {x y : E N} {f g u w χ : Line} {p q z : Field N} {O K : Set (E N)}
  {Y Z F G : E N → Line} {W : Coeff N}
open Shell ShellInvariant
variable {S T P : Field N → Prop} {J : Retraction v}
open NormalODE
variable {ρ : Field N}

open Harmonic

def polynomial (x : E N) := (((N-1 : ℕ):ℝ))⁻¹ *
  ((N:ℝ) * (axis (pole N) x * axis (pole N) x) - ‖x‖^2)

lemma quadratic (hN : 1 ≤ N) : Solid 2 (polynomial (N := N)) := by
  have ha := axis_reg (pole N)
  have hr : ContDiff ℝ ∞ (fun x : E N => ‖x‖^2) := r2_reg
  have ht : ContDiff ℝ ∞ (fun x : E N => (N:ℝ)*(axis (pole N) x * axis (pole N) x)) :=
    contDiff_const.mul (ha.mul ha)
  refine ⟨contDiff_const.mul (ht.sub hr),fun x => ?_,fun t x => ?_⟩
  · have ho := ha.contDiffAt (x := x) |>.of_le (by simp : (2:ℕ∞ω) ≤ ∞)
    unfold polynomial
    rw [Zoom.lap_mul _ ((ht.sub hr).contDiffAt.of_le (by simp)),
      Zoom.lap_sub (ht.contDiffAt.of_le (by simp)) (hr.contDiffAt.of_le (by simp)),
      Zoom.lap_mul _ (ho.mul ho),product_lap ho ho,axis_lap,← inner_gradient_left,axis_grad,
      real_inner_self_eq_norm_sq,unit_iff.mp (pole_mem hN),Zoom.lap_norm2]
    ring
  simp only [polynomial,Harmonic.axis,real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,_root_.sq_abs]
  ring

lemma angle_quad (hx : x ≠ 0) :
    quadrupole =ᶠ[𝓝 x] angle (polynomial (N := N)) := by
  filter_upwards [eventually_ne_nhds hx] with y hy
  rw [quadrupole,angle,polynomial,unit_iff.mp (direction_mem hy)]
  simp only [Harmonic.axis,direction,real_inner_smul_right]
  ring

lemma quad_lap (hN : 1 ≤ N) (hx : x ≠ 0) :
    Lap quadrupole x = -(eigen N 2/‖x‖^2)*quadrupole x := by
  rw [UC.lap_congr (angle_quad hx),(quadratic hN).angle_lap hx,(angle_quad hx).eq_of_nhds]

lemma quad_radial (hN : 1 ≤ N) (hx : x ≠ 0) :
    fderiv ℝ quadrupole x x = 0 := by
  rw [(angle_quad hx).fderiv_eq,(quadratic hN).radial_derivative hx]

lemma quad_pole (hN : 3 ≤ N) : quadrupole (pole N) = 1 := by
  have h := unit_iff.mp (pole_mem (N := N) (by omega))
  simp only [quadrupole,real_inner_self_eq_norm_sq,h,one_pow,div_one,mul_one]
  rw [Nat.cast_sub (by omega),Nat.cast_one,div_self]
  have hn : (3:ℝ) ≤ N := by exact_mod_cast hN
  linarith

lemma quad_ray (hy : y ∈ sphere N) (hr : 0 < r) :
    quadrupole (r • y) = quadrupole y := by
  simp only [quadrupole,real_inner_smul_right,norm_smul,Real.norm_of_nonneg hr.le,
    unit_iff.mp hy,mul_one,div_one,mul_div_cancel_left₀ _ hr.ne']

end Corner.SeedSeries
