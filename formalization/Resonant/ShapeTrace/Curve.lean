module
public import Resonant.TubeChart.Torus
public import Resonant.Outside.Trace
public import Resonant.ShapeSum.Model

@[expose] public noncomputable section
namespace Corner.ShapeTrace
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Physical Outside
variable {N j k i l : ℕ} {d : Data N} {v : Normal} {D : Set (E N)}
    {f g : Field N} {x y e : E N} {U V : Family N} {A : Coeff N} {γ : ℝ → E N}
    {a b s t h r C : ℝ}

structure Curve (d : Data N) (γ : ℝ → E N) : Prop where
  smooth : ContDiff ℝ ∞ γ
  on : ∀ t, γ t ∈ d.surface

lemma tangent_regular (hn : ContDiffAt ℝ ∞ d.normal y) (hf : ContDiffAt ℝ ∞ f y) :
    ContDiffAt ℝ ∞ (tangentGrad d f) y :=
  (smooth_grad (k := ∞) (hf.of_le (by simp))).sub
    (((hf.fderiv_right (m := ∞) (by simp)).clm_apply hn).smul hn)

namespace Curve
variable (H : Curve d γ)
include H

lemma project_eq (hd : Geometry d) (s : ℝ) :
    project d (γ s) (deriv γ s) = deriv γ s := by
  have ht := TubeChart.surface_inner hd (H.smooth.differentiable (by simp) s).hasDerivAt H.on
  rw [project,Data.normal,real_inner_smul_left,ht,mul_zero,zero_smul,sub_zero]

lemma first (hd : Geometry d) (hf : ContDiffAt ℝ ∞ f (γ s)) :
    HasDerivAt (f ∘ γ) ⟪tangentGrad d f (γ s),deriv γ s⟫ s := by
  rw [tangent_apply,H.project_eq hd]
  exact (hf.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s
    (H.smooth.differentiable (by simp) s).hasDerivAt

lemma second (hd : Geometry d) (hf : Smooth d.surface f) (s : ℝ) :
    iteratedDeriv 2 (f ∘ γ) s =
      cov d f 2 (γ s) (fun _ => deriv γ s) +
      cov d f 1 (γ s) (fun _ => deriv (deriv γ) s) := by
  have hn := Zoom.normal_inf hd (H.on s)
  have hu := tangent_regular hn (hf _ (H.on s))
  have hv := (hu.comp s H.smooth.contDiffAt).differentiableAt (by simp)
  have hw := (contDiff_infty_iff_deriv.mp H.smooth).2.differentiable (by simp) s
  have he : deriv (f ∘ γ) = fun t => ⟪tangentGrad d f (γ t),deriv γ t⟫ :=
    funext fun t => (H.first hd (hf _ (H.on t))).deriv
  have hx := hv.hasDerivAt.inner ℝ hw.hasDerivAt
  have hy := hv.hasDerivAt.inner ℝ (hasDerivAt_const s (deriv γ s))
  have hc : (fun z => ⟪tangentGrad d f z,deriv γ s⟫) =
      fun z => fderiv ℝ f z (project d z (deriv γ s)) :=
    funext fun _ => tangent_apply ..
  have hp := (hu.inner ℝ (contDiffAt_const (c := deriv γ s))).differentiableAt (by simp)
  have hq := hp.hasFDerivAt.comp_hasDerivAt s
    (H.smooth.differentiable (by simp) s).hasDerivAt
  have h₁ := hy.unique hq
  rw [inner_zero_right,zero_add,hc] at h₁
  rw [iteratedDeriv_succ',iteratedDeriv_one,he]
  rw [show deriv (fun t => ⟪tangentGrad d f (γ t),deriv γ t⟫) s = _ from hx.deriv]
  rw [h₁,add_comm]
  simp only [cov,H.project_eq hd,Function.comp_apply,tangent_apply]
end Curve

end Corner.ShapeTrace
