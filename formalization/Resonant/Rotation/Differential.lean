module
public import Resonant.Rotation.Smooth

@[expose] public noncomputable section
namespace Corner.Rotation
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 480000
open PairAxes (Axes standard)
variable {k j n m : ℕ} {x y z : E (k+1+j)} {a b c : E (k+1)} {e w : E (j+1)}
  {p q : Field (k+1)} {d : Data (k+1)} {D : Set (E (k+1))}
  {r s t h R : ℝ} {v : Normal}

lemma diff (hx : 0 < tau (quotient (k+1) j x)) :
    DifferentiableAt ℝ (quotient (k+1) j) x := (smooth hx).differentiableAt (by simp)

lemma proj_fst (hx : 0 < tau (quotient (k+1) j x)) (y : E (k+1+j)) :
    (small k).fst (fderiv ℝ (quotient (k+1) j) x y) = (big k j).fst y := by
  have hd := (small k).fst.hasFDerivAt.comp x (diff hx).hasFDerivAt
  rw [show (small k).fst ∘ quotient (k+1) j = (big k j).fst from funext front] at hd
  exact DFunLike.congr_fun (hd.unique (big k j).fst.hasFDerivAt) y

lemma proj_tau (hx : 0 < tau (quotient (k+1) j x)) (y : E (k+1+j)) :
    tau (fderiv ℝ (quotient (k+1) j) x y) = ⟪dir (k := k) (j := j) x,(big k j).snd y⟫ := by
  have hd := (heightL k).hasFDerivAt.comp x (diff hx).hasFDerivAt
  have hr : DifferentiableAt ℝ (fun z : E (j+1) => ‖z‖) ((big k j).snd x) :=
    differentiableAt_fun_id.norm ℝ (snd_ne hx)
  have he := hr.hasFDerivAt.comp x (big k j).snd.hasFDerivAt
  rw [show heightL k ∘ quotient (k+1) j = (fun z : E (j+1) => ‖z‖) ∘ (big k j).snd
    from funext fun z => (heightL_apply _).trans (height z)] at hd
  have hu := Shell.gradient_radial (snd_ne hx) 0
  simp only [sub_zero] at hu
  rw [← heightL_apply,← ContinuousLinearMap.comp_apply,hd.unique he,ContinuousLinearMap.comp_apply,
    ← inner_gradient_left,hu]
  rfl

lemma adjoint (hx : 0 < tau (quotient (k+1) j x)) (a : E (k+1)) (y : E (k+1+j)) :
    ⟪a,fderiv ℝ (quotient (k+1) j) x y⟫ = ⟪ray (dir (k := k) (j := j) x) a,y⟫ := by
  rw [split_inner a,proj_fst hx,proj_tau hx,(big k j).pairing (ray _ a) y,
    ray_fst,ray_snd,real_inner_smul_left]

lemma grad (hx : 0 < tau (quotient (k+1) j x))
    (hp : DifferentiableAt ℝ p (quotient (k+1) j x)) :
    gradient (p ∘ quotient (k+1) j) x =
      ray (dir (k := k) (j := j) x) (gradient p (quotient (k+1) j x)) := by
  apply ext_inner_right ℝ
  intro y
  rw [inner_gradient_left,fderiv_comp x hp (diff hx),ContinuousLinearMap.comp_apply,
    ← inner_gradient_left,adjoint hx]

end Corner.Rotation
