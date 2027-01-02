module
public import Resonant.Physical.Space
public import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts

@[expose] public noncomputable section
namespace Corner.Virial
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N : ℕ} {d : Data N} {x y : E N} {r C h : ℝ}
open Physical
variable {A K c a t s : ℝ} {u z : E N} {D : Set (E N)} {U : Family N}
    {f g φ : Field N} {X : E N → E N}

def divergence (X : E N → E N) (x : E N) :=
  ∑ i : Fin N, fderiv ℝ X x (standard i) i

lemma divergence_zero (hd : Geometry d) (hx : ContDiff ℝ 1 X) (hs : tsupport X ⊆ d.Ω) :
    IntegrableOn (divergence X) d.Ω ∧ (∫ x in d.Ω, divergence X x) = 0 := by
  have hc : HasCompactSupport X := hd.compact.of_isClosed_subset
    (isClosed_tsupport _) (hs.trans subset_closure)
  let L (i : Fin N) := (EuclideanSpace.proj i : E N →L[ℝ] ℝ)
  have hi i : Integrable (fun x => fderiv ℝ X x (standard i) i) volume :=
    (L i).integrable_comp (TauCeti.integrable_fderiv_apply_of_hasCompactSupport hx hc (standard i))
  have hz (i : Fin N) : (∫ x, fderiv ℝ X x (standard i) i) = 0 := by
    change (∫ x, L i (fderiv ℝ X x (standard i))) = 0
    rw [(L i).integral_comp_comm
        (TauCeti.integrable_fderiv_apply_of_hasCompactSupport hx hc (standard i)),
      TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport hx hc,map_zero]
  refine ⟨(integrable_finsetSum _ (fun i _ => hi i)).integrableOn,?_⟩
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x he => by
    have hh : x ∉ tsupport X := fun hx => he (hs hx)
    simp [divergence,fderiv_of_notMem_tsupport ℝ hh])]
  unfold divergence
  rw [integral_finsetSum _ (fun i _ => hi i)]
  simp [hz]

lemma divergence_smul (hf : DifferentiableAt ℝ f x) (hx : DifferentiableAt ℝ X x) :
    divergence (f • X) x = f x * divergence X x + fderiv ℝ f x (X x) := by
  have he := congrArg (fderiv ℝ f x) (vector_sum (X x))
  simp only [map_sum,map_smul,smul_eq_mul] at he
  rw [divergence,divergence,← he,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [fderiv_smul hf hx]
  simp [mul_comm]

lemma scalar_divergence (hd : Geometry d) (hx : ContDiff ℝ 1 X) (hs : tsupport X ⊆ d.Ω)
    (hf : ∀ x ∈ d.closed, ContDiffAt ℝ 1 f x) :
    IntegrableOn (divergence (f • X)) d.Ω ∧ (∫ x in d.Ω, divergence (f • X) x) = 0 := by
  refine divergence_zero hd ?_ ((tsupport_smul_subset_right f X).trans hs)
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases he : x ∈ tsupport X
  · exact (hf _ (subset_closure (hs he))).smul hx.contDiffAt
  apply (contDiffAt_const (c := (0:E N))).congr_of_eventuallyEq
  filter_upwards [notMem_tsupport_iff_eventuallyEq.mp he] with y hy
  simp [hy]

end Corner.Virial
