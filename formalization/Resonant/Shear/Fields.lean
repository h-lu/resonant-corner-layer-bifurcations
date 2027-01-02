module
public import Resonant.Shear.Linear

@[expose] public noncomputable section
namespace Corner.Shear
open Set Filter Topology Metric MeasureTheory TopologicalSpace Strip Band Asymptotics
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {F G : Strip.Field} {f g a : Line} {v : Normal} {M : Cylinder} {S : Meridian.Scale}
  {k j i n m : ℕ} {r h s t z x y b C : ℝ} {u w e d : Point → ℝ}
  {I J : Axis} {p : Plane} {q : Point}


def warp (M : Cylinder) := core (slice (Band.xx M))
def volumeZ (M : Cylinder) := core (slice (logw M))
def twist (M : Cylinder) := core (slope M)
def volumeX (M : Cylinder) (p : Plane) := fderiv ℝ (logw M) p (0,1)

lemma warp_reg (H : Strip.Frame M) : Envelope.Smooth (warp M) :=
  core_reg ((xx_smooth H).partial _)

lemma volume_reg (H : Strip.Frame M) : Envelope.Smooth (volumeZ M) :=
  core_reg ((log_smooth H).partial _)

lemma twist_reg (H : Strip.Frame M) : Envelope.Smooth (twist M) :=
  core_reg (slope_smooth H)

lemma drift_eq (M : Cylinder) (p : Plane) : Strip.drift M p = p.1 * twist M p.2 := by
  rw [Strip.drift,twist,core,Band.slope,mul_div_assoc]

lemma zz_eq (H : Strip.Frame M) (ht : M.toroidal = false) (p : Plane) : zz M p = 1 := by
  simp [Band.zz,bval,physical,Cylinder.b,ht,(H.pos _).ne']

lemma volume_zero (H : Strip.Frame M) (ht : M.toroidal = false) (x : ℝ) :
    logw M (0,x) = Real.log (Real.sqrt (1/M.ρ)) := by
  simp only [logw,uval,Function.comp_apply,physical,zero_mul,Function.uncurry_apply_pair,
    Cylinder.U,H.zero_c,Strip.Frame.zero_b,ht,Bool.false_eq_true,ite_false,mul_one]
  congr 2
  have hx := H.pos x
  have hr := H.rho
  field_simp

lemma dx_zero (H : Strip.Frame M) (ht : M.toroidal = false) (x : ℝ) :
    volumeX M (0,x) = 0 := by
  have hd := ((log_smooth H).at_zero x).differentiableAt (by simp)
  have he := (hd.hasFDerivAt.comp_hasDerivAt x
    ((hasDerivAt_const x (0:ℝ)).prodMk (hasDerivAt_id' x))).deriv
  change deriv (fun x => logw M (0,x)) x = volumeX M (0,x) at he
  rw [← he,funext (volume_zero H ht),deriv_const]

lemma tangent_lin (H : Strip.Frame M) :
    Lin (fun q => xx M (Band.loc q)) (M.ρ^2) (fun q => q.p.1 * warp M q.p.2) := by
  apply metric (xx_smooth H)
  intro x
  simp [Band.xx,bval,cval,physical,Strip.Frame.zero_b,H.zero_c,(H.pos x).ne']

lemma Lin.h_times (hf : Band.Smooth F) :
    Lin (fun q => q.h * F (Band.loc q)) 0 (fun q => F (0,q.p.2)) := by
  refine ⟨Poly.core (core_reg hf),_,Poly.space.mul (Poly.shift (tail_reg hf)),?_⟩
  filter_upwards [near.eventually (divide hf)] with q hq
  change q.h * F ((Band.loc q).1,q.p.2) = _
  rw [hq]
  simp only [Band.loc]
  ring


end Corner.Shear
