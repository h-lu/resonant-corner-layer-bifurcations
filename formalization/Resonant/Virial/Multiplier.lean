module
public import Resonant.Virial.Test
public import Resonant.Virial.Divergence

@[expose] public noncomputable section
namespace Corner.Virial
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N : ℕ} {d : Data N} {x y : E N} {r C h : ℝ}
open Counting Physical
variable {A K c a t s : ℝ} {u z : E N} {D : Set (E N)} {U : Family N}
    {f g φ : Field N} {W : Coeff N} {v : Normal} {X : E N → E N}

def action (X : E N → E N) (φ : Field N) (x : E N) :=
  fderiv ℝ φ x (X x)

lemma action_reg (hx : ContDiff ℝ 1 X) (hf : ContDiffAt ℝ 2 φ x) :
    ContDiffAt ℝ 1 (action X φ) x :=
  (hf.fderiv_right (by decide : (1:ℕ∞ω)+1 ≤ 2)).clm_apply hx.contDiffAt

lemma hess_grad (hf : ContDiffAt ℝ 2 φ x) (v w : E N) :
    ⟪fderiv ℝ (gradient φ) x v,w⟫ = fderiv ℝ (fderiv ℝ φ) x v w := by
  let L := (InnerProductSpace.toDual ℝ (E N)).symm.toContinuousLinearMap
  have ht := ((hf.fderiv_right (by decide : (1:ℕ∞ω)+1 ≤ 2)).differentiableAt
    (by decide)).hasFDerivAt
  have he : gradient φ = L ∘ fderiv ℝ φ := rfl
  rw [he,(L.hasFDerivAt.comp x ht).fderiv,ContinuousLinearMap.comp_apply]
  exact InnerProductSpace.toDual_symm_apply ..

lemma kinetic_direction (hx : ContDiff ℝ 1 X) (hf : ContDiffAt ℝ 2 φ x) :
    2 * ⟪gradient (action X φ) x,gradient φ x⟫ =
      2 * ⟪gradient φ x,fderiv ℝ X x (gradient φ x)⟫ +
      fderiv ℝ (fun z => ‖gradient φ z‖^2) x (X x) := by
  have ht := ((hf.fderiv_right (by decide : (1:ℕ∞ω)+1 ≤ 2)).differentiableAt
    (by decide)).hasFDerivAt
  have hg := ((smooth_grad (k := 1) hf).differentiableAt (by decide)).hasFDerivAt
  have he := ht.clm_apply ((hx.differentiable (by decide) x).hasFDerivAt)
  unfold action
  erw [inner_gradient_left,he.fderiv,hg.norm_sq.fderiv,
    inner_gradient_left]
  simp only [add_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply,two_smul,innerSL_apply_apply]
  rw [← real_inner_comm (gradient φ x) (fderiv ℝ (gradient φ) x (X x)),hess_grad hf,
    (hf.isSymmSndFDerivAt (by simp)).eq (X x) (gradient φ x)]
  ring

lemma density_reg (hf : ContDiffAt ℝ 2 φ x) (hz : ContDiffAt ℝ 1 (Z d U h) x) (a : ℝ) :
    ContDiffAt ℝ 1 (weak d U h a φ φ) x := by
  have hg := smooth_grad (k := 1) hf
  have ht : ContDiffAt ℝ 1 φ x := hf.of_le (by decide)
  exact (contDiffAt_const.mul (hg.inner ℝ hg)).add
    (((hz.sub contDiffAt_const).mul ht).mul ht)


lemma density_direction (hx : ContDiff ℝ 1 X) (hf : ContDiffAt ℝ 2 φ x)
    (hz : ContDiffAt ℝ 1 (Z d U h) x) (a : ℝ) :
    2 * weak d U h a φ (action X φ) x - fderiv ℝ (weak d U h a φ φ) x (X x) =
      2*h^2 * ⟪gradient φ x,fderiv ℝ X x (gradient φ x)⟫ -
        fderiv ℝ (Z d U h) x (X x) * φ x^2 := by
  have he : weak d U h a φ φ = fun y =>
      h^2 * ‖gradient φ y‖^2 + (Z d U h y - a)*φ y^2 := by
    ext; rw [weak,real_inner_self_eq_norm_sq]; ring
  have hp := (hf.differentiableAt (by decide)).hasFDerivAt
  have hq := (hz.differentiableAt (by decide)).hasFDerivAt
  have hg := ((smooth_grad (k := 1) hf).differentiableAt (by decide)).hasFDerivAt.norm_sq
  have hk := kinetic_direction hx hf
  rw [hg.fderiv] at hk
  erw [weak,he,((hg.const_mul (h^2)).add ((hq.sub_const a).mul (hp.pow 2))).fderiv,action]
  simp only [ContinuousLinearMap.comp_apply,add_apply,smul_apply,smul_eq_mul,Nat.reduceSub,pow_one]
  simp only [ContinuousLinearMap.comp_apply,smul_apply] at hk
  linear_combination h^2 * hk

end Corner.Virial
