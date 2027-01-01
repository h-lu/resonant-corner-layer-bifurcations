module
public import Resonant.SurfaceLift.Bump

@[expose] public noncomputable section
namespace Corner.SurfaceLift
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 470000
open Physical Outside
open SliceForm (tang tang_inner symmetry perp)
open Virial (divergence)
open Compression (window short)
variable {N n : ℕ} {d : Data N} {x y z e w : E N} {D : Set (E N)} {T : Collar d}
  {f g u p q V : Field N} {X Y : E N → E N} {χ η : Line} {v : Normal} {W : Coeff N}
  {r s t a b c h C K ε δ : ℝ} {i j m : ℕ}
open Surface (C2 Sheet grad energy Rep)
open Compression (lift lift_at lift_out inside lift_near)
variable {B : Sheet N} {A L M : ℝ} {ξ ζ : B.space} {v₁ v₂ : Space B.hd}

lemma diff_foot (hd : Geometry d) (T : Collar d) (hy : y ∈ d.surface)
    (ht : t ∈ window d) (hf : DifferentiableAt ℝ f y) (e : E N) :
    fderiv ℝ (f ∘ T.π) (d.atR y t) e = ⟪grad d f y,fderiv ℝ T.π (d.atR y t) e⟫ := by
  have hh := (T.local_info _ (RefBuild.atR_mem hd hy (short T ht))).2.2.1.differentiableAt (by simp)
  have hg := (T.inverse y hy _ (short T ht)).2
  rw [fderiv_comp _ (by rwa [hg] : DifferentiableAt ℝ f (T.π (d.atR y t))) hh,
    ContinuousLinearMap.comp_apply,hg,grad,tang_inner,(SliceForm.foot hd T hy ht e).1]

lemma derivative (hd : Geometry d) (hD : Label d D) (T : Collar d)
    (hc : Cut χ d.r₀) (hf : C2 D f) (hy : y ∈ D) (ht : t ∈ window d) (e : E N) :
    ⟪gradient (bump T D χ f) (d.atR y t),e⟫ =
      χ t * ⟪grad d f y,fderiv ℝ T.π (d.atR y t) e⟫ +
      f y * (deriv χ t * ⟪d.normal y,e⟫) := by
  have hm := hD.1 hy
  have ha := RefBuild.atR_mem (T := T) hd hm (short T ht)
  obtain ⟨_,hρ,hπ,_⟩ := T.local_info _ ha
  obtain ⟨h₁,h₂⟩ := T.inverse y hm _ (short T ht)
  have hu := hρ.differentiableAt (by simp)
  have hv := (hf _ hy).differentiableAt (by decide)
  have hv' : DifferentiableAt ℝ f (T.π (d.atR y t)) := by rwa [h₂]
  have hχ := hc.2.1.differentiable (by simp)
  rw [inner_gradient_left,(near hd hD T hc hy ht f).fderiv_eq,fderiv_mul ((hχ _).comp _ hu)
    (hv'.comp _ (hπ.differentiableAt (by simp))),add_apply,
    smul_apply,smul_apply,diff_foot hd T hm ht hv,
    fderiv_comp _ (hχ _) hu,ContinuousLinearMap.comp_apply,
    ← inner_gradient_left (f := T.ρ),RefBuild.normal_distance hd ha,
    Function.comp_apply,Function.comp_apply,h₁,h₂]
  simp [smul_eq_mul,mul_comm]

end Corner.SurfaceLift
