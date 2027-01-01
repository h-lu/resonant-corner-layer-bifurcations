module
public import Resonant.Flatten.Parity

/-! Even reflection as a genuine H¹ function. Both the distributional
derivative and the representatives in the two L² spaces are identified. -/
@[expose] public noncomputable section
namespace Corner.Flatten
open MeasureTheory Set Filter Topology Metric TopologicalSpace TauCeti Elliptic
open scoped RealInnerProductSpace ContDiff NNReal Distributions
set_option autoImplicit false
variable {N : ℕ} {e x y v : E N} {r : ℝ}

lemma even_weak (he : ‖e‖ = 1) (u : W (upper e r)) :
    HasWeakFDerivOn volume (B N r) (evenVal e (W1p.value u))
      (fun x => innerSL ℝ (evenGrad e (W1p.gradient u) x)) := by
  have hi : IsFiniteMeasure (volume.restrict (ball (0:E N) r)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  apply hasWeakFDerivOn_iff.mpr
  intro v
  have hval := mem_val he u
  have hg : MemLp (fun x => innerSL ℝ (evenGrad e (W1p.gradient u) x) v) 2
      (volume.restrict (ball 0 r)) := by
    simpa only [innerSL_apply_apply,real_inner_comm v] using
      (mem_grad he u).continuousLinearMap_comp (innerSL ℝ v)
  have hv : IntegrableOn _ (ball (0 : E N) r) := hval.integrable (by norm_num)
  have hd : IntegrableOn _ (ball (0 : E N) r) := hg.integrable (by norm_num)
  apply (hasWeakLineDerivOn_iff (Ω := B N r) hv.locallyIntegrableOn hd.locallyIntegrableOn).mpr
  intro φ hφ hc hs
  have h₁ := (show MemLp (fun x => fderiv ℝ φ x v) 2 (volume.restrict (ball 0 r)) from
    ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hc.fderiv_apply ℝ _)).integrable_mul hval
  have h₂ := (show MemLp φ 2 (volume.restrict (ball 0 r)) from
    hφ.continuous.memLp_of_hasCompactSupport hc).integrable_mul hg
  have h := evenExpr_zero he u v (hφ.of_le (by simp)) hc hs (h₁.add h₂)
  have h' : (∫ x in ball 0 r, fderiv ℝ φ x v * evenVal e (W1p.value u) x) +
      (∫ x in ball 0 r, φ x * innerSL ℝ (evenGrad e (W1p.gradient u) x) v) = 0 := by
    exact (integral_add h₁ h₂).symm.trans h
  have hz (x) (hx : x ∉ ball 0 r) : φ =ᶠ[𝓝 x] 0 :=
    notMem_tsupport_iff_eventuallyEq.mp fun h => hx (hs h)
  rw [add_eq_zero_iff_eq_neg,
    setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => by rw [(hz x hx).fderiv_eq]; simp),
    setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => by rw [(hz x hx).eq_of_nhds]; simp)] at h'
  simp only [smul_eq_mul, fun x => (hφ.differentiable (by simp) x).lineDeriv_eq_fderiv (v := v)]
  exact h'

structure IsEvenExt (u : W (upper e r)) (w : W (B N r)) : Prop where
  val : ⇑(W1p.value w) =ᵐ[volume.restrict (ball 0 r)] evenVal e (W1p.value u)
  grad : ⇑(W1p.gradient w) =ᵐ[volume.restrict (ball 0 r)] evenGrad e (W1p.gradient u)

lemma even_ext (he : ‖e‖ = 1) (u : W (upper e r)) : ∃ w, IsEvenExt u w := by
  have ha := mem_val he u
  have hb := mem_grad he u
  have hw := ((even_weak he u).congr_ae ha.coeFn_toLp.symm).congr_ae_deriv
    (hb.coeFn_toLp.symm.fun_comp (innerSL ℝ))
  refine ⟨W1p.mk _ _ hw,?_⟩
  constructor
  · rw [W1p.value_mk]; exact ha.coeFn_toLp
  · rw [W1p.gradient_mk]; exact hb.coeFn_toLp

end Corner.Flatten
