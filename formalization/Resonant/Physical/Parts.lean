module
public import Resonant.Physical.Calculus
public import TauCeti.Analysis.Sobolev.W1p.IntegrationByParts

/-! Green's identity with an interior cutoff, for an arbitrary H¹ test. -/
public noncomputable section
namespace Corner.Physical
open MeasureTheory Filter Set Topology Metric TopologicalSpace TauCeti
open scoped ContDiff RealInnerProductSpace
set_option autoImplicit false
variable {N : ℕ} {d : Data N} {u v : Field N} {f : PhysicalJet N}

lemma parts_one (hd : Geometry d) (hf : SobolevOne d f) (i : Fin N)
    (hv : ContDiff ℝ 1 v) (hc : HasCompactSupport v) (hs : tsupport v ⊆ d.Ω) :
    Integrable (fun x => UC.D i v x * f.val x + v x * f.grad x i) (volume.restrict d.Ω) ∧
    (∫ x in d.Ω, UC.D i v x * f.val x + v x * f.grad x i) = 0 := by
  have h₁ : MemLp (UC.D i v) 2 (volume.restrict d.Ω) :=
    (UC.d_cont hv i).memLp_of_hasCompactSupport (UC.d_compact hc i)
  have h₂ : MemLp v 2 (volume.restrict d.Ω) := hv.continuous.memLp_of_hasCompactSupport hc
  have hi : Integrable (fun x => UC.D i v x * f.val x) (volume.restrict d.Ω) := h₁.integrable_mul hf.1
  have hj : Integrable (fun x => v x * f.grad x i) (volume.restrict d.Ω) := h₂.integrable_mul (mem_partial hf.2.1 i)
  refine ⟨hi.add hj,?_⟩
  obtain ⟨w,hw⟩ := represent hd hf
  obtain ⟨L,hL⟩ := hv.lipschitzWith_of_hasCompactSupport hc (by decide)
  have h := W1p.setIntegral_lineDeriv_mul_value_eq_neg (by norm_num) w hL hc hs (standard i)
  rw [integral_add hi hj,add_eq_zero_iff_eq_neg]
  refine Eq.trans ?_ (h.trans (congrArg Neg.neg ?_))
  · refine integral_congr_ae ?_
    filter_upwards [hw.1] with x hx
    rw [(hv.differentiable (by decide) x).lineDeriv_eq_fderiv,hx]
    rfl
  · refine integral_congr_ae ?_
    filter_upwards [hw.2] with x hx
    rw [hx,inner_standard]

lemma parts_cutoff (hd : Geometry d) (hf : SobolevOne d f)
    (hu : ∀ x ∈ d.closed, ContDiffAt ℝ 2 u x) (hv : ContDiff ℝ 1 v)
    (hc : HasCompactSupport v) (hs : tsupport v ⊆ d.Ω) :
    Integrable (fun x => v x * (Lap u x * f.val x + ⟪gradient u x,f.grad x⟫) +
      fderiv ℝ v x (gradient u x) * f.val x) (volume.restrict d.Ω) ∧
    (∫ x in d.Ω, v x * (Lap u x * f.val x + ⟪gradient u x,f.grad x⟫) +
      fderiv ℝ v x (gradient u x) * f.val x) = 0 := by
  let w (i : Fin N) := fun x => v x * UC.D i u x
  have hW (i) : ContDiff ℝ 1 (w i) := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ tsupport v
    · exact hv.contDiffAt.mul (d_smooth i (hu x (subset_closure (hs hx))))
    · apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
      simp [w,hy]
  have hw (i) := parts_one hd hf i (hW i) (hc.mul_right) (tsupport_mul_subset_left.trans hs)
  let W i := fun x => UC.D i (w i) x * f.val x + w i x * f.grad x i
  have he : (fun x => v x * (Lap u x * f.val x + ⟪gradient u x,f.grad x⟫) +
      fderiv ℝ v x (gradient u x) * f.val x) =ᵐ[volume.restrict d.Ω] fun x => ∑ i, W i x := by
    filter_upwards [ae_restrict_mem hd.isOpen.measurableSet] with x hx
    exact (sum_rule (hv.differentiable (by decide) x) (hu _ (subset_closure hx)) f).symm
  have hi : ∀ i ∈ Finset.univ, Integrable (W i) (volume.restrict d.Ω) := fun i _ => (hw i).1
  refine ⟨(integrable_finsetSum _ hi).congr he.symm,?_⟩
  rw [integral_congr_ae he,integral_finsetSum _ hi]
  exact Finset.sum_eq_zero (fun i _ => (hw i).2)

end Corner.Physical
