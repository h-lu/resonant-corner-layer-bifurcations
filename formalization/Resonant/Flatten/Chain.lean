module
public import Resonant.Flatten.Second

/-! A chain rule for diagonal Hessian entries, also used for the
physical Laplacian in a moving coordinate frame. -/
@[expose] public noncomputable section
namespace Corner.Flatten
open MeasureTheory Set Filter Topology Metric TopologicalSpace TauCeti Elliptic
open scoped RealInnerProductSpace ContDiff NNReal Distributions
set_option autoImplicit false
variable {N : ℕ} {e x y v : E N} {r : ℝ}
variable {f g : Field N} {F : E N → E N}

lemma Hess_congr (h : f =ᶠ[𝓝 x] g) : Hess f x = Hess g x :=
  (h.fderiv (𝕜 := ℝ)).fderiv_eq

lemma Hess_chain (hF : ContDiffAt ℝ 2 F x) (hf : ContDiffAt ℝ 2 f (F x)) (v : E N) :
    Hess (f ∘ F) x v v = Hess f (F x) (fderiv ℝ F x v) (fderiv ℝ F x v) +
      fderiv ℝ f (F x) (fderiv ℝ (fderiv ℝ F) x v v) := by
  have he : D (f ∘ F) v =ᶠ[𝓝 x] fun y => fderiv ℝ f (F y) (fderiv ℝ F y v) := by
    filter_upwards [hF.eventually (by decide),hF.continuousAt.eventually
      (hf.eventually (by decide))] with y hy hz
    rw [D,fderiv_comp y (hz.differentiableAt (by decide)) (hy.differentiableAt (by decide))]
    rfl
  have h₁ := ((hf.fderiv_right (by decide : (1:ℕ∞ω)+1 ≤ 2)).differentiableAt
    (by decide)).hasFDerivAt.comp x (hF.differentiableAt (by decide)).hasFDerivAt
  have h₂ := ((hF.fderiv_right (by decide : (1:ℕ∞ω)+1 ≤ 2)).differentiableAt
    (by decide)).hasFDerivAt.clm_apply (hasFDerivAt_const v x)
  rw [← D_deriv (hf.comp x hF),he.fderiv_eq]
  change fderiv ℝ (fun y => (fderiv ℝ f ∘ F) y (fderiv ℝ F y v)) x v = _
  rw [(h₁.clm_apply h₂).fderiv]
  simp [Hess,add_comm]

def IsEvenOn (e : E N) (r : ℝ) (f : Field N) := EqOn (f ∘ R e) f (ball 0 r)

lemma IsEvenOn.germ (h : IsEvenOn e r f) (hx : x ∈ ball 0 r) : f ∘ R e =ᶠ[𝓝 x] f :=
  EqOn.eventuallyEq_of_mem h (isOpen_ball.mem_nhds hx)

lemma IsEvenOn.normal (h : IsEvenOn e r f) (he : ‖e‖ = 1) (hf : ContDiffAt ℝ 1 f x)
    (hx : x ∈ ball 0 r) (hz : height e x = 0) : D f e x = 0 := by
  have ha : ContDiffAt ℝ 1 f (R e x) := (reflect_tangent he hz).symm ▸ hf
  have hh := congrArg (fun L : E N →L[ℝ] ℝ => L e) ((h.germ hx).fderiv_eq (𝕜 := ℝ))
  rw [((ha.differentiableAt (by decide)).hasFDerivAt.comp x (R e).hasFDerivAt).fderiv] at hh
  change fderiv ℝ f (R e x) (R e e) = fderiv ℝ f x e at hh
  rw [reflect_tangent he hz,reflect_e he,map_neg] at hh
  unfold D
  linarith

lemma Hess_R (he : ‖e‖ = 1) (hf : ContDiffAt ℝ 2 f (R e x)) :
    Hess (f ∘ R e) x e e = Hess f (R e x) e e := by
  have h := Hess_chain (R e).contDiff.contDiffAt hf e
  have hd : fderiv ℝ (R e) = fun _ => (R e).toContinuousLinearEquiv.toContinuousLinearMap :=
    funext fun _ => (R e).hasFDerivAt.fderiv
  simp only [hd,fderiv_const_apply,ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv,reflect_e he,map_neg] at h
  simpa using h

end Corner.Flatten
