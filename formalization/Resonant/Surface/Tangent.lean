module
public import Resonant.SliceForm.Trace
public import Resonant.Virial.Divergence

@[expose] public noncomputable section
namespace Corner.Surface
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

def grad (d : Data N) (f : Field N) (y : E N) := tang d y f

lemma grad_reg (hd : Geometry d) (hy : y ∈ d.surface) (hf : ContDiffAt ℝ 2 f y) :
    ContDiffAt ℝ 1 (grad d f) y := by
  have h₁ := smooth_grad (k := 1) hf
  have h₂ := normal_reg hd hy
  exact h₁.sub ((h₂.inner ℝ h₁).smul h₂)

lemma normal_smooth (hd : Geometry d) (hy : y ∈ d.surface) :
    ContDiffAt ℝ ∞ d.normal y := by
  have hg := smooth_grad (k := ∞) ((hd.gap_smooth _ hy.1).of_le (by simp))
  have hp : 0 < ‖gradient d.q y‖ := hd.positive _ hy
  exact ((hg.norm ℝ (norm_pos_iff.mp hp)).inv hp.ne').smul hg

lemma grad_smooth (hd : Geometry d) (hy : y ∈ d.surface) (hf : ContDiffAt ℝ ∞ f y) :
    ContDiffAt ℝ ∞ (grad d f) y := by
  have h₁ := smooth_grad (k := ∞) (hf.of_le (by simp))
  have h₂ := normal_smooth hd hy
  exact h₁.sub ((h₂.inner ℝ h₁).smul h₂)

lemma grad_perp (hd : Geometry d) (hy : y ∈ d.surface) (f : Field N) :
    ⟪d.normal y,grad d f y⟫ = 0 := perp hd hy _

lemma grad_dot (f : Field N) (he : ⟪d.normal y,e⟫ = 0) :
    ⟪grad d f y,e⟫ = fderiv ℝ f y e := by
  rw [grad,tang_inner,project,he,zero_smul,sub_zero]

lemma trace_project (hd : Geometry d) (hy : y ∈ d.surface) (A : E N →L[ℝ] E N) :
    (∑ i, A (project d y (standard i)) i) =
    ∑ i, ⟪A (project d y (standard i)),project d y (standard i)⟫ := by
  have hp : ∑ i, d.normal y i • project d y (standard i) = 0 := by
    simp only [project,inner_standard,smul_sub,smul_smul,Finset.sum_sub_distrib,vector_sum,
      ← Finset.sum_smul,← Physical.inner_eq,real_inner_self_eq_norm_sq,normal_norm hd hy,
      one_pow,one_smul,sub_self]
  have hz := congrArg (fun z => ⟪A z,d.normal y⟫) hp
  simp only [map_sum,map_smul,real_inner_smul_left,sum_inner,map_zero,inner_zero_left] at hz
  conv_rhs =>
    enter [2,i]
    arg 3; unfold project
  conv_rhs =>
    enter [2,i]
    rw [inner_sub_right,real_inner_smul_right,inner_standard,inner_standard]
  rw [Finset.sum_sub_distrib,hz,sub_zero]

lemma trace_grad (hd : Geometry d) (hy : y ∈ d.surface) (hf : ContDiffAt ℝ 2 f y)
    (T : Collar d) : divergence (grad d f ∘ T.π) y = surfaceLap d f y := by
  rw [divergence,surfaceLap]
  have hm := (grad_reg hd hy hf).differentiableAt one_ne_zero
  have hu := (T.reg_base hd hy).2.differentiableAt one_ne_zero
  simp only [fderiv_comp _ (show DifferentiableAt ℝ (grad d f) (T.π y) by rwa [(T.base hd hy).2]) hu,
    ContinuousLinearMap.comp_apply,RefBuild.foot_deriv hd T hy,(T.base hd hy).2]
  rw [trace_project hd hy]
  refine Finset.sum_congr rfl fun i _ => ?_
  have eq : (fun z => cov d f 1 z (fun _ => project d y (standard i))) =
      fun z => ⟪grad d f z,project d y (standard i)⟫ := by
    funext z
    rw [grad,tang_inner,cov]
    rfl
  change _ = fderiv ℝ (fun z => cov d f 1 z (fun _ => project d y (standard i))) y
    (project d y (standard i))
  rw [eq,fderiv_inner_apply ℝ hm (differentiableAt_const _),fderiv_const_apply,
    zero_apply,inner_zero_right,zero_add]

end Corner.Surface
