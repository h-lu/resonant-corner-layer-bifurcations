module
public import Resonant.Inverse.ForcedDecay

@[expose] public noncomputable section
namespace Corner.NormalODE
open Set Filter MeasureTheory Topology Metric TopologicalSpace Tangential.LineForm Energy
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 90000
set_option maxHeartbeats 1000000
variable {V f g u w : Line} {v : Normal} {W : Weight} {a b c r s t δ : ℝ}



variable {p F : H} {U : graph W}

def jdual (W : Weight) : H →L[ℝ] graph W :=
  ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := graph W) (F := H) (J W)

lemma jdual_eq (F : H) (U : graph W) : ⟪jdual W F,U⟫ = ⟪F,J W U⟫ :=
  ContinuousLinearMap.adjoint_inner_left (𝕜 := ℝ) (E := graph W) (F := H) (J W) _ _

/-- Riesz representative of the shifted equation. A unit penalty
is used precisely in the resonant ground-state direction. -/
def form (W : Weight) (c : ℝ) (p : H) : graph W →L[ℝ] graph W :=
  ContinuousLinearMap.id ℝ _ - (jdual W).comp
    (((c • ContinuousLinearMap.id ℝ H) - (innerSL ℝ p).smulRight p).comp (J W))

lemma pairing (c : ℝ) (p : H) (U Y : graph W) :
    ⟪form W c p U,Y⟫ = ⟪U,Y⟫ - c*⟪J W U,J W Y⟫ + ⟪p,J W U⟫*⟪p,J W Y⟫ := by
  simp only [form,sub_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,
    smul_apply,ContinuousLinearMap.smulRight_apply,innerSL_apply_apply,inner_sub_left,
    jdual_eq,real_inner_smul_left]
  ring

lemma form_inv (hs : Shift V W δ)
    (hi : ∀ U, form W c p U = 0 → U = 0) : (form W c p).IsInvertible := by
  let r : H →L[ℝ] H := c • ContinuousLinearMap.id ℝ H - (innerSL ℝ p).smulRight p
  let K := (jdual W).comp (r.comp (J W))
  have hc : IsCompactOperator K := ((compact hs.lower).clm_comp r).clm_comp (jdual W)
  rcases hc.hasEigenvalue_or_mem_resolventSet one_ne_zero with he|hr
  · obtain ⟨u,hu⟩ := he.exists_hasEigenvector
    have hKu : K u = u := by simpa only [one_smul,ContinuousLinearMap.coe_coe] using hu.apply_eq_smul
    exact (hu.2 (hi u (sub_eq_zero.mpr hKu.symm))).elim
  have hunit : IsUnit (1 - K : graph W →L[ℝ] graph W) := by
    simpa only [spectrum.mem_resolventSet_iff, Algebra.algebraMap_eq_smul_one, one_smul] using hr
  exact ⟨ContinuousLinearEquiv.unitsEquiv ℝ (graph W) hunit.unit, hunit.unit_spec⟩

lemma cert (hu : form W c p U = (jdual W) F) (h : ⟪p,J W U⟫ = 0) :
    Forced U c F := by
  intro Y
  simpa only [h,zero_mul,add_zero,hu,jdual_eq] using
    (pairing c p U Y).symm

lemma regular_inv (hs : Shift V W δ) (hn : ¬ ∃ w, LineMode V (-b) w) :
    (form W (δ-b) 0).IsInvertible := by
  refine form_inv hs fun U hu => no_eigen hs hn ?_
  have h := cert (F := 0) (by rwa [map_zero] : form W (δ-b) 0 U = _) (inner_zero_left _)
  intro Y
  have he := h Y
  rw [inner_zero_left] at he
  exact sub_eq_zero.mp he

lemma form_smooth (W : Weight) (p : H) : ContDiff ℝ ∞ (fun c => form W c p) := by
  exact contDiff_const.sub (contDiff_const.clm_comp
    (((contDiff_id.smul contDiff_const).sub contDiff_const).clm_comp contDiff_const))

lemma iso_near (hi : (form W c p).IsInvertible) :
    ∀ᶠ y in 𝓝 c, (form W y p).IsInvertible := by
  have hc : Continuous (fun b => form W b p) := (form_smooth W p).continuous
  exact hc.continuousAt.eventually
    (ContinuousLinearMap.isOpen_setOfPred_isInvertible.eventually_mem hi)

def inv (W : Weight) (p : H) (c : ℝ) (F : H) := (form W c p).inverse ((jdual W) F)

lemma inv_eq (hi : (form W c p).IsInvertible) (F : H) :
    form W c p (inv W p c F) = (jdual W) F := by
  exact (hi.inverse_apply_eq.mp rfl).symm

lemma inv_smooth (hi : (form W c p).IsInvertible) (F : H) :
    ContDiffAt ℝ ∞ (Function.uncurry (inv W p)) (c,F) := by
  have hc : ContDiff ℝ ∞ (fun z : ℝ × H => form W z.1 p) := (form_smooth W p).comp contDiff_fst
  exact (hi.contDiffAt_map_inverse.comp (f := fun z : ℝ × H => form W z.1 p) (c,F)
    hc.contDiffAt).clm_apply ((jdual W).contDiff.contDiffAt.comp _ contDiffAt_snd)


end Corner.NormalODE

