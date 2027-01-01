module
public import Resonant.SeedSeries.Action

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

def rho (x : E N) := ‖x‖ - 1
def curvature (x : E N) := ((N:ℝ)-1)/‖x‖
def radialD (p : Field N) (x : E N) := ⟪gradient rho x,gradient p x⟫
def mix (p : Field N) (x : E N) := curvature x * p x + 2*radialD p x

lemma rho_smooth (hx : x ≠ 0) : ContDiffAt ℝ ∞ rho x :=
  (contDiffAt_id.norm ℝ hx).sub contDiffAt_const

lemma curv_smooth (hx : x ≠ 0) : ContDiffAt ℝ ∞ curvature x :=
  contDiffAt_const.div (contDiffAt_id.norm ℝ hx) (norm_ne_zero_iff.mpr hx)

lemma rho_grad (hx : x ≠ 0) : gradient rho x = direction x := gradient_radial hx 1

lemma rho_unit (hx : x ≠ 0) : ‖gradient rho x‖ = 1 := by
  rw [rho_grad hx,unit_iff.mp (direction_mem hx)]

lemma rho_lap (hx : x ≠ 0) : Lap rho x = curvature x := by
  have hs : ContDiffAt ℝ 2 Harmonic.radius x := contDiffAt_id.norm ℝ hx
  have ht : Lap rho x = Lap Harmonic.radius x := by
    rw [show (rho : Field N) = Harmonic.radius - (fun _ => 1) from rfl,Lap,
      hs.laplacian_sub contDiffAt_const,InnerProductSpace.laplacian_const,Pi.zero_apply,sub_zero]
    rfl
  rw [ht,curvature]
  exact (eq_div_iff (norm_ne_zero_iff.mpr hx)).mpr ((mul_comm _ _).trans (Harmonic.norm_lap hx))

lemma d_smooth (hx : x ≠ 0) (hp : ContDiffAt ℝ ∞ p x) :
    ContDiffAt ℝ ∞ (radialD p) x :=
  ((rho_smooth hx).gradient_right (m := ∞) (by simp)).inner ℝ (hp.gradient_right (m := ∞) (by simp))

lemma mix_smooth (hx : x ≠ 0) (hp : ContDiffAt ℝ ∞ p x) :
    ContDiffAt ℝ ∞ (mix p) x :=
  ((curv_smooth hx).mul hp).add (contDiffAt_const.mul (d_smooth hx hp))

lemma grad_scale (hp : DifferentiableAt ℝ p x) (a : ℝ) :
    gradient (fun y => p y * a) x = a • gradient p x := by
  apply ext_inner_right ℝ
  intro w
  rw [real_inner_smul_left,inner_gradient_left,inner_gradient_left,
    (hp.hasFDerivAt.mul_const a).fderiv]
  simp

lemma spatial_lap (hp : ContDiffAt ℝ ∞ p x) (f : Line) :
    RefBuild.slow (tensor p f) x = tensor (Lap p) f x := by
  ext s
  have hs : ContDiffAt ℝ ∞ (fun y => f s * p y) x := contDiffAt_const.mul hp
  have he : (fun y => tensor p f y s) = fun y => f s * p y :=
    funext fun _ => mul_comm _ _
  have ht : RefBuild.slow (tensor p f) x s = Lap (fun y => f s * p y) x := by
    rw [RefBuild.lap_axes hs,← he]
    simp only [RefBuild.slow,Finset.sum_apply]
    rfl
  rw [ht,Zoom.lap_mul _ (hp.of_le (by simp))]
  exact mul_comm _ _

lemma spatial_mix (hx : x ≠ 0) (hp : ContDiffAt ℝ ∞ p x) (f : Line) :
    RefBuild.mixed rho (tensor p f) x = tensor (mix p) (deriv f) x := by
  have he : NormalODE.rd (tensor p f) 1 = tensor p (deriv f) := by
    ext y t
    simp only [NormalODE.rd,tensor,iteratedDeriv_one]
    exact deriv_const_mul_field (p y)
  ext s
  rw [mixed_eq (rho_smooth hx),rho_lap hx,he]
  simp only [tensor,Pi.smul_apply,smul_eq_mul,
    grad_scale (hp.differentiableAt (by simp)),real_inner_smul_right,mix,radialD]
  ring

end Corner.SeedSeries
