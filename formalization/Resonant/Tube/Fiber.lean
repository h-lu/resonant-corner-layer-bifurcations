module
public import Resonant.Tube.Determinant
public import Resonant.Zoom.Core

@[expose] public noncomputable section
namespace Corner.Tube
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 450000
open Physical Outside
variable {N n : ℕ} {d : Data N} {x y z u e : E N} {r s t h a b : ℝ}
  {S D K : Set (E N)} {T : Collar d} {I : Set ℝ} {ξ η : E n} {A : E n →ₗ[ℝ] E N}
  {Φ : E n → E N} {v : Model n}

open RefBuild

lemma normal_perp (hd : Geometry d) (hy : y ∈ d.surface) (w : E N) :
    ⟪d.normal y, fderiv ℝ d.normal y w⟫ = 0 := by
  apply unit_deriv ((normal_reg hd hy).differentiableAt one_ne_zero) _ w
  filter_upwards [Zoom.kappa_around hd hy] with z hz
  rw [Data.normal,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hz.1)]
  exact inv_mul_cancel₀ hz.1.ne'

structure OnSurface (d : Data N) (Φ : E n → E N) (ξ : E n) : Prop where
  reg : DifferentiableAt ℝ Φ ξ
  near : ∀ᶠ z in 𝓝 ξ, Φ z ∈ d.surface

lemma OnSurface.mem (h : OnSurface d Φ ξ) : Φ ξ ∈ d.surface := h.near.self_of_nhds

lemma OnSurface.tangent (h : OnSurface d Φ ξ) (hd : Geometry d) (w : E n) :
    ⟪d.normal (Φ ξ), fderiv ℝ Φ ξ w⟫ = 0 := by
  have he : d.q ∘ Φ =ᶠ[𝓝 ξ] fun _ => (0:ℝ) := h.near.mono fun _ hh => hh.2
  have hv := DFunLike.congr_fun (he.fderiv_eq (𝕜 := ℝ)) w
  rw [fderiv_comp ξ ((hd.gap_smooth _ h.mem.1).differentiableAt (by simp)) h.reg,
    ContinuousLinearMap.comp_apply,fderiv_fun_const,Pi.zero_apply,zero_apply] at hv
  rw [Data.normal,real_inner_smul_left,inner_gradient_left,hv,mul_zero]

def lift (d : Data N) (Φ : E n → E N) (v : Model n) :=
  d.atR (Φ v.snd) v.fst

lemma OnSurface.lift_diff (h : OnSurface d Φ v.snd) (hd : Geometry d) :
    DifferentiableAt ℝ (lift d Φ) v := by
  have hm := h.reg.hasFDerivAt.comp v (horizontal n).hasFDerivAt
  have hg := ((normal_reg hd h.mem).differentiableAt one_ne_zero).hasFDerivAt.comp v hm
  exact (hm.add ((vertical n).hasFDerivAt.smul hg)).differentiableAt

lemma OnSurface.matrix (h : OnSurface d Φ v.snd) (hd : Geometry d) :
    (fderiv ℝ (lift d Φ) v).toLinearMap =
      append (d.normal (Φ v.snd))
        ((shift (fderiv ℝ d.normal (Φ v.snd)).toLinearMap v.fst).comp
          (fderiv ℝ Φ v.snd).toLinearMap) := by
  have hm := h.reg.hasFDerivAt.comp v (horizontal n).hasFDerivAt
  have hg := ((normal_reg hd h.mem).differentiableAt one_ne_zero).hasFDerivAt.comp v hm
  have he : fderiv ℝ (lift d Φ) v = _ :=
    (hm.add ((vertical n).hasFDerivAt.smul hg)).fderiv
  rw [he]
  apply LinearMap.ext
  intro w
  simp only [append_apply,shift,LinearMap.comp_apply,LinearMap.add_apply,
    LinearMap.smul_apply,LinearMap.id_apply,ContinuousLinearMap.coe_coe,add_apply,smul_apply,
    ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.comp_apply,vertical_apply,
    horizontal_apply,Function.comp_apply]
  abel

lemma OnSurface.normDet (h : OnSurface d Φ v.snd) (hd : Geometry d)
    (hn : Module.finrank ℝ (Model n) = Module.finrank ℝ (E N)) :
    (fderiv ℝ (lift d Φ) v).normDet = |jac d (Φ v.snd) v.fst| * (fderiv ℝ Φ v.snd).normDet := by
  rw [h.matrix hd]
  exact shift_norm hn (normal_norm hd h.mem) (h.tangent hd) _ (normal_perp hd h.mem) _


end Corner.Tube
