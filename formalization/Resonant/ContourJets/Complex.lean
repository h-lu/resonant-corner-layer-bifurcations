module
public import Resonant.PairResolvent.Shape
public import Resonant.Mixed.Solve
public import Resonant.JetPull.Chain

@[expose] public noncomputable section
namespace Corner.ContourJets
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Away Mixed JetPull
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 500000
variable {ι X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {x : X} {R : Regime ι} {a : ι → X} {F : ι → X → Y} {n k : ℕ} {b : Bool}
  {f g d : ι → X → ℝ} {ξ : ι → X → ℂ} {S : Scale} {T : ι → X → Op S}

section
variable [NormedSpace ℂ Y] [IsScalarTower ℝ ℂ Y]
  [NormedSpace ℂ Z] [IsScalarTower ℝ ℂ Z]

lemma cmul (hξ : Path R a false n ξ) (hf : Path R a b n F) :
    Path R a b n (fun i x => ξ i x • F i x) :=
  (hξ.clm ((ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] Y →L[ℂ] Y).bilinearRestrictScalars ℝ)).app hf

lemma op {A : ι → X → Y →L[ℂ] Z} (hA : Path R a false n A) (hf : Path R a b n F) :
    Path R a b n (fun i x => A i x (F i x)) :=
  (hA.clm (ContinuousLinearMap.restrictScalarsL ℂ Y Z ℝ ℝ)).app hf

omit [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedSpace ℂ Z] [IsScalarTower ℝ ℂ Z] in
lemma restrict {A : Y →L[ℂ] Y} (h : A.IsInvertible) :
    (A.restrictScalars ℝ).IsInvertible ∧
      (A.restrictScalars ℝ).inverse = A.inverse.restrictScalars ℝ := by
  obtain ⟨e,rfl⟩ := h
  refine ⟨⟨e.restrictScalars ℝ,rfl⟩,?_⟩
  change (e.restrictScalars ℝ).toContinuousLinearMap.inverse = _
  rw [ContinuousLinearMap.inverse_equiv,ContinuousLinearMap.inverse_equiv]
  rfl

lemma solve [CompleteSpace Y] {A : ι → X → Y →L[ℂ] Y} (hA : Path R a false n A)
    (hi : ∀ᶠ i in R.l, (A i (a i)).IsInvertible)
    (hc : Cost R false (fun i => (A i (a i)).inverse)) (hf : Path R a b n F) :
    Path R a b n (fun i x => (A i x).inverse (F i x)) := by
  have hu := hA.clm (ContinuousLinearMap.restrictScalarsL ℂ Y Y ℝ ℝ)
  have hv := hu.inverse (hi.mono fun _ h => (restrict h).1)
    ((hc.clm (ContinuousLinearMap.restrictScalarsL ℂ Y Y ℝ ℝ)).congr
      (hi.mono fun _ h => (restrict h).2))
  apply (hv.app hf).congr
  filter_upwards [hA.reg,hi] with i hs hh
  filter_upwards [hs.continuousAt.eventually hh.eventually_nhds] with y hy
  exact (DFunLike.congr_fun (restrict hy).2 (F i y)).symm

end

lemma form (ht : Path R a false n T) (hz : Path R a false n ξ) :
    Path R a false n (fun i x => PairContour.form (T i x) (ξ i x)) :=
  ht.sub (cmul hz (Run.const R a n (Meridian.base S)))

end Corner.ContourJets
