module
public import Corner.PhysicalForms
public import Resonant.Physical.Domain
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic

/-! Identify the coordinate test in SobolevOne with the distributional
Fréchet derivative on the physical open set, in both directions. -/
@[expose] public noncomputable section
namespace Corner
open MeasureTheory Filter Set Topology Metric TopologicalSpace TauCeti
open scoped ContDiff RealInnerProductSpace
set_option autoImplicit false
variable {N : ℕ} {d : Data N} {u : PhysicalJet N}

lemma Geometry.finite (hd : Geometry d) : IsFiniteMeasure (volume.restrict d.Ω) :=
  ⟨by rw [Measure.restrict_apply_univ]
      exact lt_of_le_of_lt (measure_mono subset_closure) hd.compact.measure_lt_top⟩

namespace Physical
def standard (i : Fin N) : E N := EuclideanSpace.single i 1

lemma inner_standard (z : E N) (i : Fin N) : ⟪z,standard i⟫ = z i := by
  rw [real_inner_comm]
  simp [standard,EuclideanSpace.inner_single_left]

lemma fderiv_standard (φ : Field N) (x : E N) (i : Fin N) :
    fderiv ℝ φ x (standard i) = gradient φ x i := by
  rw [← inner_gradient_left,inner_standard]

lemma vector_sum (z : E N) : ∑ i, z i • standard i = z := by
  simpa [standard] using (EuclideanSpace.basisFun (Fin N) ℝ).sum_repr z

lemma local_L2 {F : Type*} [NormedAddCommGroup F] {f : E N → F} (hd : Geometry d)
    (hf : MemLp f 2 (volume.restrict d.Ω)) : LocallyIntegrableOn f d.Ω volume := by
  have := hd.finite
  exact (show IntegrableOn f d.Ω volume from hf.integrable (by norm_num)).locallyIntegrableOn

lemma partial_iff (hd : Geometry d) (hu : MemLp u.val 2 (volume.restrict d.Ω))
    (hg : MemLp u.grad 2 (volume.restrict d.Ω)) (i : Fin N) :
    HasWeakLineDerivOn volume hd.openSet u.val (fun x => u.grad x i) (standard i) ↔
      ∀ φ : Field N, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ d.Ω →
        (∫ x in d.Ω, u.val x * gradient φ x i + u.grad x i * φ x) = 0 := by
  have hi : MemLp (fun x => u.grad x i) 2 (volume.restrict d.Ω) :=
    hg.continuousLinearMap_comp (EuclideanSpace.proj i : E N →L[ℝ] ℝ)
  rw [hasWeakLineDerivOn_iff (Ω := hd.openSet) (local_L2 hd hu) (local_L2 hd hi)]
  refine forall_congr' fun φ => forall_congr' fun hφ => forall_congr' fun hc =>
    forall_congr' fun hs => ?_
  have h₁ : Integrable (fun x => u.val x * gradient φ x i) (volume.restrict d.Ω) := by
    simp_rw [← fderiv_standard]
    exact hu.integrable_mul (show MemLp (fun x => fderiv ℝ φ x (standard i)) 2 _ from
      ((hφ.continuous_fderiv (by simp)).clm_apply
        continuous_const).memLp_of_hasCompactSupport (hc.fderiv_apply ℝ _))
  have h₂ : Integrable (fun x => u.grad x i * φ x) (volume.restrict d.Ω) :=
    hi.integrable_mul (show MemLp φ 2 _ from hφ.continuous.memLp_of_hasCompactSupport hc)
  have he (x : E N) : lineDeriv ℝ φ x (standard i) = gradient φ x i :=
    (hφ.differentiable (by simp) x).lineDeriv_eq_fderiv.trans (fderiv_standard _ _ _)
  have hz (x : E N) (hx : x ∉ d.Ω) : φ =ᶠ[𝓝 x] 0 :=
    notMem_tsupport_iff_eventuallyEq.mp fun h => hx (hs h)
  simp only [smul_eq_mul,he]
  rw [integral_add h₁ h₂,add_eq_zero_iff_eq_neg,
    setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => by rw [← fderiv_standard,(hz x hx).fderiv_eq]; simp),
    setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => by rw [(hz x hx).eq_of_nhds]; simp)]
  simp_rw [mul_comm (gradient φ _ i),mul_comm (φ _)]

lemma weak_iff (hd : Geometry d) :
    SobolevOne d u ↔ MemLp u.val 2 (volume.restrict d.Ω) ∧
      MemLp u.grad 2 (volume.restrict d.Ω) ∧
      HasWeakFDerivOn volume hd.openSet u.val (fun x => innerSL ℝ (u.grad x)) := by
  constructor
  · rintro ⟨hu,hg,hw⟩
    refine ⟨hu,hg,?_⟩
    apply (hasWeakFDerivOn_iff).mpr
    intro w
    have hh (i : Fin N) : HasWeakLineDerivOn volume hd.openSet u.val
        (fun x => u.grad x i) (standard i) :=
      (partial_iff hd hu hg i).mpr fun φ hφ hc h => hw φ hφ hc h i
    have hs := HasWeakLineDerivOn.sum_direction (Ω := hd.openSet) (w := fun i => w i • standard i)
      (u' := fun i => w i • (fun x => u.grad x i)) Finset.univ (local_L2 hd hu)
      (fun i _ => (hh i).smul_direction _)
    have he : (fun x => ∑ i, (w i • (fun t => u.grad t i)) x) =
        fun x => innerSL ℝ (u.grad x) w := by
      ext x
      have h := congrArg (innerSL ℝ (u.grad x)) (vector_sum w)
      simpa only [map_sum,map_smul,innerSL_apply_apply,inner_standard,Pi.smul_apply] using h
    rw [he,vector_sum] at hs
    exact hs
  · rintro ⟨hu,hg,hw⟩
    refine ⟨hu,hg,fun φ hφ hc hs i => (partial_iff hd hu hg i).mp ?_ _ hφ hc hs⟩
    simpa only [innerSL_apply_apply,inner_standard] using hw.hasWeakLineDerivOn (standard i)

end Physical
end Corner
