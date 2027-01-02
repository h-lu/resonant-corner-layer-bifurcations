module
public import Resonant.PairOrbit.Clear

@[expose] public noncomputable section
namespace Corner.OperatorJets
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Away Mixed JetPull
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 500000
variable {ι X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {x : X} {R : Regime ι} {a : ι → X} {F : ι → X → Y} {n k : ℕ} {b : Bool}
  {f g d : ι → X → ℝ} {ξ : ι → X → ℂ} {S : Scale} {T : ι → X → Op S}
open Orbit Strip ContourJets
open scoped BoundedContinuousFunction
variable {q : Strip.Plane} {p : ι → Strip.Plane} {U : ι → X → Strip.Plane → ℝ}
  {I : Set ℝ} {A ρ h r : ℝ} {t : Param} {i j : Axis} {m : ℕ}
  {v : Normal} {P : Revolution} {B : ShapeStrip.Block v P}

lemma cost {u : ι → Strip.Plane →ᵇ ℝ}
    (h : ∀ p : ι → Strip.Plane, Cost R b (fun i => u i (p i))) : Cost R b u := by
  have he (i : ι) : ∃ q, ‖u i‖ ≤ 2*‖u i q‖ := by
    by_contra! hh
    have hn : ‖u i‖ ≤ ‖u i‖/2 :=
      (BoundedContinuousFunction.norm_le (by positivity)).mpr fun q => by linarith only [hh q]
    linarith only [hn,hh 0,norm_nonneg (u i 0)]
  choose p hp using he
  apply Cost.of_le ((Isolate.norm_cost (h p)).mul_left (Cost.const R 2))
  filter_upwards with i
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ 2*‖u i (p i)‖)]
  exact hp i

lemma test {V : ι → X → Strip.Plane →ᵇ ℝ} (hs : ∀ᶠ i in R.l, ContDiffAt ℝ ∞ (V i) (a i))
    (h : ∀ p : ι → Strip.Plane, Path R a b n (fun i x => V i x (p i))) : Path R a b n V := by
  induction n generalizing V with
  | zero => exact ⟨hs,cost fun p => (h p).val⟩
  | succ n ih =>
    apply (ih hs (fun p => (h p).down)).build
    intro w hw
    apply ih (hs.mono fun _ hi =>
      (hi.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const)
    intro p
    apply ((h p).next hw).congr
    filter_upwards [hs] with i hi
    filter_upwards [Mixed.nearby hi] with x hx
    let L : (Strip.Plane →ᵇ ℝ) →L[ℝ] ℝ := BoundedContinuousFunction.evalCLM ℝ (p i)
    exact (DFunLike.congr_fun (L.hasFDerivAt.comp x hx.hasFDerivAt).fderiv (w i)).symm

lemma uniform (hs : ∀ i, Orbit.Uniform (U i))
    (h : ∀ p : ι → Strip.Plane, Path R a b n (fun i x => U i x (p i))) :
    Path R a b n (fun i x => Strip.mult (U i x)) := by
  have he : Path R a b n (fun i => (hs i).bcf) :=
    test (Eventually.of_forall fun i => (hs i).contDiff.contDiffAt) h
  let L := Complex.ofRealCLM.compLeftContinuousBounded Strip.Plane
  apply ((he.clm L).clm (actL.restrictScalars ℝ)).congr
  filter_upwards with i
  filter_upwards with x
  exact congrArg Strip.multiply (bMap_eq _ (F := U i x) (fun _ => rfl)).symm

end Corner.OperatorJets
