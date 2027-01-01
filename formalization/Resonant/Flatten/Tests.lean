module
public import Resonant.Flatten.Local

/-! A half-patch test function is lifted to the physical space and
extended by zero, with an open collar where it vanishes. -/
public noncomputable section
namespace Corner.Flatten
open MeasureTheory Set Filter Topology Metric TopologicalSpace TauCeti Elliptic
open scoped RealInnerProductSpace ContDiff NNReal Distributions
set_option autoImplicit false
variable {N : ℕ} {e x y v : E N} {r : ℝ}
variable {s : ℝ} {V f : Field N} {Ω : Set (E N)} {F Φ : E N → E N}
variable {φ ψ : Field N}

namespace Chart
variable (c : Chart Ω e r F Φ)
include c

lemma lift_test (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ ball 0 r) :
    ∃ ψ : Field N, ContDiff ℝ 1 ψ ∧ HasCompactSupport ψ ∧
      (∀ y ∉ Φ '' ball 0 r, ψ =ᶠ[𝓝 y] 0) ∧
      ∀ x ∈ ball 0 r, ψ =ᶠ[𝓝 (Φ x)] φ ∘ F := by
  let U := Φ '' ball 0 r
  let ψ : Field N := U.indicator (φ ∘ F)
  have hi (y) (hy : y ∈ U) : ψ =ᶠ[𝓝 y] φ ∘ F := by
    filter_upwards [c.open_image.mem_nhds hy] with z hz
    exact indicator_of_mem hz _
  have hk : IsCompact (Φ '' tsupport φ) := hc.image_of_continuousOn (c.Φ_cont.mono hs)
  have hK : tsupport ψ ⊆ Φ '' tsupport φ := by
    refine closure_minimal ?_ hk.isClosed
    intro y hy
    by_cases h : y ∈ U
    · obtain ⟨x,hx,rfl⟩ := h
      refine ⟨x,subset_tsupport _ ?_,rfl⟩
      have hh : ψ (Φ x) = φ x :=
        (hi _ (mem_image_of_mem _ hx)).eq_of_nhds.trans (congrArg φ (c.inv hx))
      exact fun hz => hy (hh.trans hz)
    · exact (hy (indicator_of_notMem h _)).elim
  have ho (y) (hy : y ∉ U) : ψ =ᶠ[𝓝 y] 0 :=
    notMem_tsupport_iff_eventuallyEq.mp (mt (fun h => image_mono hs (hK h)) hy)
  refine ⟨ψ,?_,hk.of_isClosed_subset (isClosed_tsupport _) hK,ho,fun x hx =>
    hi _ (mem_image_of_mem Φ hx)⟩
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y ∈ U
  · refine ContDiffAt.congr_of_eventuallyEq ?_ (hi _ hy)
    obtain ⟨x,hx,rfl⟩ := hy
    exact hφ.contDiffAt.comp _ ((c.forward _ (ball_subset_closedBall hx)).of_le (by decide))
  · exact contDiffAt_const.congr_of_eventuallyEq (ho y hy)

lemma lift_grad (hφ : ContDiff ℝ 1 φ) (hx : x ∈ ball 0 r)
    (hψ : ψ =ᶠ[𝓝 (Φ x)] φ ∘ F) :
    gradient ψ (Φ x) = (fderiv ℝ F (Φ x)).adjoint (gradient φ x) := by
  apply ext_inner_right ℝ
  intro w
  rw [inner_gradient_left,hψ.fderiv_eq,fderiv_comp _ (hφ.differentiable (by decide) _) (c.F_diff hx),
    c.inv hx,ContinuousLinearMap.adjoint_inner_left,inner_gradient_left]
  rfl

lemma grad_cancel (hx : x ∈ ball 0 r) (v : E N) :
    (fderiv ℝ F (Φ x)).adjoint ((fderiv ℝ Φ x).adjoint v) = v := by
  apply ext_inner_right ℝ
  intro w
  rw [ContinuousLinearMap.adjoint_inner_left,ContinuousLinearMap.adjoint_inner_left,
    ← ContinuousLinearMap.comp_apply,c.d_left hx]
  rfl

lemma integral_pull (g : Field N) (hz : ∀ y ∉ Φ '' ball 0 r, g y = 0) :
    (∫ y in Ω, g y) = ∫ x in (upper e r : Set (E N)), jac Φ x * g (Φ x) := by
  have hh := setIntegral_eq_integral_of_forall_compl_eq_zero
    (μ := volume.restrict Ω) (s := Φ '' ball 0 r) hz
  rw [Measure.restrict_restrict c.open_image.measurableSet,inter_comm,← c.image_upper] at hh
  exact hh.symm.trans (integral_image_eq_integral_abs_det_fderiv_smul volume
    (upper e r).isOpen.measurableSet (fun _ hx => (c.Φ_diff hx.1).hasFDerivAt.hasFDerivWithinAt)
    (c.inj.mono inter_subset_left) g)

end Chart
end Corner.Flatten
