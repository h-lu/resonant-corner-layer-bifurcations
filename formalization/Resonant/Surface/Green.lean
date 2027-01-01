module
public import Resonant.Surface.Flux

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

def C2 (D : Set (E N)) (f : Field N) := ∀ y ∈ D, ContDiffAt ℝ 2 f y

lemma c2 (hf : Smooth D f) : C2 D f := fun y hy => (hf y hy).of_le (by simp)
lemma C2.one (hf : C2 D f) (hy : y ∈ D) : ContDiffAt ℝ 1 f y := (hf y hy).of_le (by decide)
lemma C2.cont (hf : C2 D f) : ContinuousOn f D :=
  fun _ hy => (hf _ hy).continuousAt.continuousWithinAt
lemma grad_cont (hd : Geometry d) (hD : Label d D) (hf : C2 D f) :
    ContinuousOn (grad d f) D :=
  fun _ hy => (grad_reg hd (hD.1 hy) (hf _ hy)).continuousAt.continuousWithinAt

lemma lap_cont (hd : Geometry d) (hD : Label d D) (hf : C2 D f) :
    ContinuousOn (surfaceLap d f) D := by
  obtain ⟨T⟩ := collar hd
  refine ContinuousOn.congr (f := divergence (grad d f ∘ T.π)) ?_
    fun _ hy => (trace_grad hd (hD.1 hy) (hf _ hy) T).symm
  intro y hy
  have h₁ := (T.reg_base hd (hD.1 hy)).2
  have h₂ : ContDiffAt ℝ 1 (grad d f) (T.π y) := by
    rw [(T.base hd (hD.1 hy)).2]
    exact grad_reg hd (hD.1 hy) (hf _ hy)
  exact (div_cont (h₂.comp _ h₁)).continuousWithinAt

lemma product (hd : Geometry d) (hD : Label d D) (T : Collar d) (hy : y ∈ D)
    (hf : C2 D f) (hg : C2 D g) :
    divergence ((g • grad d f) ∘ T.π) y =
      g y * surfaceLap d f y + ⟪grad d g y,grad d f y⟫ := by
  have hi := hD.1 hy
  have ht := (T.reg_base hd hi).2.differentiableAt one_ne_zero
  have h₀ : DifferentiableAt ℝ g (T.π y) := by
    rw [(T.base hd hi).2]; exact (hg _ hy).differentiableAt (by decide)
  have h₁ : DifferentiableAt ℝ (grad d f) (T.π y) := by
    rw [(T.base hd hi).2]; exact (grad_reg hd hi (hf _ hy)).differentiableAt one_ne_zero
  change divergence ((g ∘ T.π) • (grad d f ∘ T.π)) y = _
  rw [Virial.divergence_smul (h₀.comp y ht) (h₁.comp y ht),trace_grad hd hi (hf _ hy),
    fderiv_comp y h₀ ht,ContinuousLinearMap.comp_apply,RefBuild.foot_deriv hd T hi,
    Function.comp_apply,Function.comp_apply,(T.base hd hi).2,← tang_inner]
  rfl

theorem green (hd : Geometry d) (hD : Label d D) (hf : C2 D f) (hg : C2 D g) :
    (∫ y in D, g y * surfaceLap d f y + ⟪grad d g y,grad d f y⟫ ∂area N) = 0 := by
  obtain ⟨T⟩ := collar hd
  have hx : ∀ y ∈ D, ContDiffAt ℝ 1 (g • grad d f) y :=
    fun y hy => (hg.one hy).smul (grad_reg hd (hD.1 hy) (hf _ hy))
  refine Eq.trans (setIntegral_congr_fun (Locality.label_compact hd hD).measurableSet
    (fun _ hy => (product hd hD T hy hf hg).symm)) (flux hd hD T hx ?_)
  intro y hy
  rw [Pi.smul_apply',real_inner_smul_right,grad_perp hd (hD.1 hy),mul_zero]

end Corner.Surface
