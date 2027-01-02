module
public import Resonant.Reduce.Polynomial

@[expose] public noncomputable section
namespace Corner.Reduce
open Set Filter MeasureTheory Topology Metric TopologicalSpace TauCeti Physical Nonlinear Folds
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N k m : ℕ} {B : Base N} {x y : E N} {f g φ : Field N} {u v w z p q : X B}
    {h a b c μ : ℝ} {U : Family N}

variable {A : Resolution B h (U h)} {ξ η : E k}
namespace Part
variable (T : Part A (Icc (-a) a) k) (ha : 0 < a)



lemma branch_analytic (hb : ‖T.branch p ξ ha‖ < a/4) :
    ContDiffAt ℝ ω (fun η => T.branch p η ha) ξ := by
  let F := fun v => T.chart v p ha
  let w := T.branch p ξ ha
  have hf : ContDiff ℝ ω F := by unfold F chart; fun_prop
  have he : F w = T.put ξ := by
    unfold F chart
    rw [← nonlinear_eq ha (show ‖w‖ < a/4 from hb)]
    exact (eq_sub_iff_add_eq.mp (T.branch_eq ha p ξ))
  obtain ⟨G,h0,hG,hg,_⟩ := invert_local (v := w) hf.contDiffAt (T.chart_diff ha p hb)
  rw [he] at h0 hG hg
  have h : ContDiffAt ℝ ω (fun η => G (T.put η)) ξ :=
    hG.comp ξ T.put.contDiff.contDiffAt
  have hl : ∀ᶠ η in 𝓝 ξ, ‖G (T.put η)‖ < a/4 :=
    h.continuousAt.norm.eventually (Iio_mem_nhds (by dsimp only; rw [h0]; exact hb))
  apply h.congr_of_eventuallyEq
  filter_upwards [hl,(T.put.continuous.tendsto ξ).eventually hg] with η hl hg
  symm
  refine (T.fixed ha p η).choose_spec.2 _ ?_
  change T.put η - T.inv ha (p+nonlinear ha (G (T.put η))) = G (T.put η)
  rw [nonlinear_eq ha hl,sub_eq_iff_eq_add]
  exact hg.symm

lemma local_square (hb : ‖T.branch p ξ ha‖ < a/4) :
    ∀ᶠ η in 𝓝 ξ, nonlinear ha (T.branch p η ha) = (T.branch p η ha)^2 := by
  filter_upwards [(T.branch_analytic ha hb).continuousAt.norm.eventually (Iio_mem_nhds hb)]
    with η hη
  exact nonlinear_eq ha hη

lemma reduced_analytic (hb : ‖T.branch p ξ ha‖ < a/4) :
    ContDiffAt ℝ ω (T.reduced ha p) ξ := by
  have hh : ContDiffAt ℝ ω (fun η => T.get (T.image η + (p+(T.branch p η ha)^2))) ξ := by
    have ht := T.branch_analytic ha hb
    fun_prop
  refine hh.congr_of_eventuallyEq ((T.local_square ha hb).mono fun η hη => ?_)
  rw [reduced,hη]

def tangent (p : X B) (ξ : E k) (ha : 0 < a) : E k →L[ℝ] X B :=
  fderiv ℝ (fun η => T.branch p η ha) ξ

def jac (p : X B) (ξ : E k) (ha : 0 < a) := fderiv ℝ (T.reduced ha p) ξ

lemma get_tangent (hb : ‖T.branch p ξ ha‖ < a/4) (η : E k) :
    T.get (T.tangent p ξ ha η) = η := by
  have ht := ((T.branch_analytic ha hb).differentiableAt (by simp)).hasFDerivAt
  have hh := T.get.hasFDerivAt.comp ξ ht
  have he : (T.get.comp (T.tangent p ξ ha)) = ContinuousLinearMap.id ℝ _ :=
    hh.unique ((hasFDerivAt_id _).congr_of_eventuallyEq (Eventually.of_forall fun x =>
      T.branch_get ha p x))
  exact DFunLike.congr_fun he η

lemma deriv_acts (hb : ‖T.branch p ξ ha‖ < a/4) (η : E k) :
    Acts h (A.base + h • T.branch p ξ ha) (T.tangent p ξ ha η) (T.put (T.jac p ξ ha η)) := by
  let w := T.branch p ξ ha
  have ht : HasFDerivAt (fun η => T.branch p η ha) (T.tangent p ξ ha) ξ :=
    ((T.branch_analytic ha hb).differentiableAt (by simp)).hasFDerivAt
  have hg : HasFDerivAt (T.reduced ha p) (T.jac p ξ ha) ξ :=
    ((T.reduced_analytic ha hb).differentiableAt (by simp)).hasFDerivAt
  have hl := (L (h^3) A.base).hasFDerivAt.comp ξ ht
  have hr := ((S B).hasFDerivAt.comp ξ ((T.put.hasFDerivAt.comp ξ hg).sub
    ((d_square ht).const_add p))).const_smul h
  have he := hl.unique (hr.congr_of_eventuallyEq (by
    filter_upwards [T.local_square ha hb] with z hz
    have hp := T.projected ha z p
    rw [hz] at hp
    exact hp))
  have ha' : Acts h A.base (T.tangent p ξ ha η)
      (T.put (T.jac p ξ ha η) - twice w (T.tangent p ξ ha η)) :=
    DFunLike.congr_fun he η
  have he' := ha'.shift w
  rwa [twice_apply,sub_add_cancel] at he'

end Part


end Corner.Reduce

