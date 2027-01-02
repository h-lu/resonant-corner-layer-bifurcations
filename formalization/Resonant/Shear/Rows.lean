module
public import Resonant.Shear.Fields

@[expose] public noncomputable section
namespace Corner.Shear
open Set Filter Topology Metric MeasureTheory TopologicalSpace Strip Band Asymptotics
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {F G : Strip.Field} {f g a : Line} {v : Normal} {M : Cylinder} {S : Meridian.Scale}
  {k j i n m : ℕ} {r h s t z x y b C : ℝ} {u w e d : Point → ℝ}
  {I J : Axis} {p : Plane} {q : Point}


lemma Lin.neg (hu : Lin u r w) : Lin (fun q => -u q) (-r) (fun q => -w q) := by
  obtain ⟨hw,e,he,hh⟩ := hu
  refine ⟨hw.neg,_,he.neg,?_⟩
  filter_upwards [hh] with q hq
  rw [hq]
  ring

lemma Lin.sub {u' w' : Point → ℝ} (hu : Lin u r w) (hv : Lin u' s w') :
    Lin (fun q => u q - u' q) (r-s) (fun q => w q - w' q) := by
  simpa only [sub_eq_add_neg] using hu.add hv.neg

lemma z_lin (H : Strip.Frame M) :
    Lin (fun q => rateZ M q.h q.p) 0 (fun q => volumeZ M q.p.2) := by
  refine (Lin.h_times ((log_smooth H).partial (1,0))).congr ?_ rfl (fun _ => rfl)
  filter_upwards [Band.chain H] with q hq
  rw [rateZ,hq,show rescale q.h (1,0) = q.h • ((1,0):Plane) by
    apply Prod.ext <;> simp [rescale],map_smul,smul_eq_mul]

lemma drift_lin (H : Strip.Frame M) :
    Lin (fun q => q.h * Strip.drift M q.p) 0 (fun q => q.p.1 * twist M q.p.2) :=
  ⟨Poly.space.mul (Poly.core (twist_reg H)),_,Poly.const 0,
    Eventually.of_forall fun q => by simp only [drift_eq,mul_zero,add_zero,zero_add]⟩

lemma x_lin (H : Strip.Frame M) (ht : M.toroidal = false) :
    Lin (fun q => q.h * rateX M q.h q.p) 0 (fun _ => 0) := by
  have hx := Lin.h_times ((log_smooth H).partial (0,1))
  refine (hx.sub ((drift_lin H).mul (z_lin H))).congr ?_ (by ring) ?_
  · filter_upwards [Band.chain H] with q hq
    rw [rateX,hq,show rescale q.h (0,1) = (0,1) by
      apply Prod.ext <;> simp [rescale],mul_sub,mul_assoc]
  intro q
  have he : fderiv ℝ (logw M) (0,q.p.2) (0,1) = 0 := dx_zero H ht _
  simp only [he,mul_zero,zero_mul,zero_add,sub_zero]

def normal1 (M : Cylinder) (p : Plane) : Row := ![-volumeZ M p.2,0,0]
def tangent1 (M : Cylinder) (p : Plane) : Row := ![0,-(p.1 * twist M p.2),0]

lemma normal_lin (H : Strip.Frame M) (i : Axis) :
    Lin (fun q => dZ M q.h q.p i) (Strip.normal i) (fun q => normal1 M q.p i) := by
  fin_cases i
  · exact (z_lin H).neg.congr EventuallyEq.rfl neg_zero (fun _ => rfl)
  · exact Lin.const 1
  exact Lin.const 0

lemma angular_lin (H : Strip.Frame M) (ht : M.toroidal = false) (i : Axis) :
    Lin (fun q => nx M q i) (Strip.tangent i) (fun q => tangent1 M q.p i) := by
  fin_cases i
  · exact ((x_lin H ht).neg).congr EventuallyEq.rfl neg_zero (fun _ => neg_zero)
  · exact (drift_lin H).neg.congr EventuallyEq.rfl neg_zero (fun _ => rfl)
  exact Lin.const 1


end Corner.Shear
