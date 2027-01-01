module
public import Resonant.Physical.Compact
public import TauCeti.Analysis.Sobolev.LipschitzDomain.RellichKondrachov

/-! Subcritical compactness for the signed cubic functional on the
physical domain, including dimension five. -/
@[expose] public noncomputable section
namespace Corner.Outside
open Set Filter MeasureTheory Topology Metric TopologicalSpace TauCeti Physical
open scoped ContDiff RealInnerProductSpace ENNReal NNReal
set_option autoImplicit false
variable {N : ℕ} {d : Data N} {hd : Geometry d} {h : ℝ} {u v : Field N}

instance third_fact : Fact (1 ≤ (3:ℝ≥0∞)) := ⟨by norm_num⟩

abbrev Third (d : Data N) := Lp ℝ 3 (volume.restrict d.Ω)

set_option maxHeartbeats 650000 in
lemma compact_third (hd : Geometry d) (hN : N ≤ 5) :
    ∃ S : Space hd →L[ℝ] Third d, IsCompactOperator S ∧
      ∀ u, ⇑(S u) =ᵐ[volume.restrict d.Ω] ⇑(J hd u) := by
  let e := identify hd.nontrivialDim
  have hl := lipschitz hd e one_pos
  let O : Opens (Model (N-1)) := ⟨e '' d.Ω,e.toHomeomorph.isOpenMap _ hd.isOpen⟩
  have hU : (hd.openSet : Set (E N)) = e ⁻¹' (O : Set (Model (N-1))) :=
    (e.toEquiv.preimage_image _).symm
  have hb : Bornology.IsBounded (O : Set (Model (N-1))) := e.lipschitzWith.isBounded_image hd.bounded
  have hdim : Module.finrank ℝ (Model (N-1)) = N := by
    rw [← e.toLinearEquiv.finrank_eq]; simp [E]
  have hq : (2:ℝ≥0∞)⁻¹ < (3:ℝ≥0∞)⁻¹ + (Module.finrank ℝ (Model (N-1)) : ℝ≥0∞)⁻¹ := by
    rw [hdim]
    have hlo := hd.dim
    have hpos : 0 < N := by omega
    apply (ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)).mp
    rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
    interval_cases N <;> norm_num
  obtain ⟨S,hS,hs⟩ := W1p.exists_isCompactOperator_of_isLipschitzDomainWith
    (Ω := O) (p := 2) (q := 3) (by norm_num) hq hl hb
  let T := Wkp.compLinearIsometryEquiv (p := 2) e.measurePreserving hU 1
  have he : MeasurePreserving e (volume.restrict d.Ω) (volume.restrict (O : Set _)) :=
    by
      change MeasurePreserving e (volume.restrict (hd.openSet : Set _)) _
      rw [hU]
      exact e.measurePreserving.restrict_preimage O.isOpen.measurableSet
  let P := (Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 3) ℝ e he).toContinuousLinearMap
  let R := T.symm.toContinuousLinearEquiv.toContinuousLinearMap
  refine ⟨P.comp (S.comp R),(hS.comp_clm R).clm_comp P,?_⟩
  intro u
  obtain ⟨w,rfl⟩ := T.surjective u
  change ⇑(Lp.compMeasurePreserving e he (S (T.symm (T w)))) =ᵐ[_] _
  rw [LinearIsometryEquiv.symm_apply_apply]
  erw [J_val (hd := hd) (T w)]
  have hv := Wkp.value_compLinearIsometryEquiv_ae (p := 2) e.measurePreserving hU 1 w
  rw [Wkp.value_one,Wkp.value_one] at hv
  refine (Lp.coeFn_compMeasurePreserving _ he).trans ?_
  filter_upwards [he.quasiMeasurePreserving.ae (hs w),hv] with x hx hx'
  exact hx.trans hx'.symm

end Corner.Outside
