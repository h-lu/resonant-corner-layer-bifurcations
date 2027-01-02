module
public import Resonant.SeedSeries.Radial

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

structure Quad (O : Set (E N)) (p : Field N) : Prop where
  smooth : Smooth O p
  factor : ∃ q, Rot O q ∧ EqOn p (q*quadrupole) O

lemma Quad.basic (ho : Patch O) : Quad O quadrupole :=
  ⟨fun _ hx => quad_smooth (ho.ne hx),1,Rot.const _ 1,by rw [one_mul]; exact fun _ _ => rfl⟩

lemma Quad.ray (hp : Quad O p) (hN : 3 ≤ N) (ho : Patch O)
    (hy : y ∈ sphere N) (hr : 0 < r) (hx : r • y ∈ O) :
    p (r • y) = quadrupole y * p (r • pole N) := by
  obtain ⟨q,hq,he⟩ := hp.factor
  have heq : ‖r • y‖ = ‖r • pole N‖ := by
    rw [norm_smul,norm_smul,unit_iff.mp hy,unit_iff.mp (Harmonic.pole_mem (by omega))]
  have hpo : r • pole N ∈ O := by
    rw [← Submodule.reflection_sub heq]
    exact ho.symm _ hx
  rw [he hx,he hpo,Pi.mul_apply,Pi.mul_apply,hq.ray hx heq,
    quad_ray hy hr,quad_ray (Harmonic.pole_mem (by omega)) hr,quad_pole hN,mul_one,mul_comm]

lemma Quad.mul (hp : Rot O p) (hq : Quad O q) : Quad O (p*q) := by
  obtain ⟨z,hz,he⟩ := hq.factor
  refine ⟨fun _ hx => (hp.smooth _ hx).mul (hq.smooth _ hx),_,hp.mul hz,fun x hx => ?_⟩
  rw [Pi.mul_apply,he hx,Pi.mul_apply,Pi.mul_apply,Pi.mul_apply,mul_assoc]

lemma Quad.d (hp : Quad O p) (ho : Patch O) (hN : 1 ≤ N) : Quad O (radialD p) := by
  obtain ⟨q,hq,he⟩ := hp.factor
  refine ⟨fun _ hx => d_smooth (ho.ne hx) (hp.smooth _ hx),_,hq.d ho,fun x hx => ?_⟩
  have hn := ho.ne hx
  have ht : p =ᶠ[𝓝 x] q*quadrupole := (ho.isOpen.eventually_mem hx).mono fun _ h => he h
  have hv : ⟪gradient rho x,gradient quadrupole x⟫ = 0 := by
    rw [rho_grad hn,direction,real_inner_smul_left,real_inner_comm,inner_gradient_left,
      quad_radial hN hn,mul_zero]
  rw [radialD,ht.gradient_eq,RefBuild.grad_mul ((hq.smooth _ hx).differentiableAt (by simp))
      ((quad_smooth hn).differentiableAt (by simp)),inner_add_right,
    real_inner_smul_right,real_inner_smul_right,hv,Pi.mul_apply,radialD]
  ring

lemma Quad.lap (hp : Quad O p) (ho : Patch O) (hN : 1 ≤ N) : Quad O (Lap p) := by
  obtain ⟨q,hq,he⟩ := hp.factor
  have ha := (hq.lap ho).add (hq.mul ho.eig_rot)
  refine ⟨fun _ hx => Zoom.lap_inf (hp.smooth _ hx),_,ha,fun x hx => ?_⟩
  have hn := ho.ne hx
  have ht : p =ᶠ[𝓝 x] fun y => q y*quadrupole y :=
    (ho.isOpen.eventually_mem hx).mono fun _ h => he h
  obtain ⟨a,ha⟩ := hq.parallel ho hx
  rw [UC.lap_congr ht,Harmonic.product_lap ((hq.smooth _ hx).of_le (by simp))
    ((quad_smooth hn).of_le (by simp)),quad_lap hN hn,← ha,map_smul,quad_radial hN hn]
  simp only [Pi.add_apply,Pi.mul_apply,eigCoeff,smul_zero]
  ring

end Corner.SeedSeries
