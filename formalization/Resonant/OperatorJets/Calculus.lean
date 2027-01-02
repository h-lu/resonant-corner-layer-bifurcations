module
public import Resonant.OperatorJets.Local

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
variable {D : ι → X → Strip.Plane} {W : ι → X → Param} {w : X → Param} {l : X → Strip.Plane}
  {M : ι → ℕ} {G : ι → X → (Strip.Plane → ℝ)}

section
variable {V : Type} [NormedAddCommGroup V] 
  [NormedSpace ℂ V] [NormedSpace ℂ Y] [IsScalarTower ℝ ℂ Y]
  [NormedSpace ℂ Z] [IsScalarTower ℝ ℂ Z]
  {E : ι → X → Y →L[ℂ] Z} {L : ι → X → V →L[ℂ] Y}

lemma compose (he : Path R a false n E) (hl : Path R a false n L) :
    Path R a false n (fun i x => (E i x).comp (L i x)) :=
  op (he.clm ((ContinuousLinearMap.compL ℂ V Y Z).restrictScalars ℝ)) hl

lemma composeAt {e : X → Y →L[ℂ] Z} {d : X → V →L[ℂ] Y}
    (he : ContDiffAt ℝ ∞ e x) (hd : ContDiffAt ℝ ∞ d x) :
    ContDiffAt ℝ ∞ (fun t => (e t).comp (d t)) x :=
  by
    have h := (((ContinuousLinearMap.compL ℂ V Y Z).bilinearRestrictScalars ℝ).contDiff.contDiffAt.comp
      x he).clm_apply hd
    exact h
end

lemma sum {α : Type} (J : Finset α) {f : α → ι → X → Y}
    (h : ∀ j ∈ J, Path R a b n (f j)) :
    Path R a b n (fun i x => ∑ j ∈ J, f j i x) := by
  induction J using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Run.fixed (Cost.zero ..)
  | @insert t J ht ih =>
    simp only [Finset.sum_insert ht]
    exact (h _ (Finset.mem_insert_self ..)).add (ih fun j hj => h _ (Finset.mem_insert_of_mem hj))

lemma fixed {e : Param → Y} (h : ContDiff ℝ ∞ e)
    (hw : Path R a false n W) (hz : ∀ᶠ i in R.l, W i (a i) = 0) :
    Path R a false n (fun i x => e (W i x)) :=
  chain (compact isCompact_singleton (fun _ _ => h.contDiffAt) hz n) hw

lemma slot (S : Scale) (i : Axis) (hw : Path R a false n W)
    (hz : ∀ᶠ i in R.l, W i (a i) = 0) :
    Path R a false n (fun k x => rotateSlot S i (W k x)) :=
  fixed (smooth_slot S i) hw hz

lemma entry (S : Scale) (i j : Axis)
    (hw : Path R a false n W) (hz : ∀ᶠ i in R.l, W i (a i) = 0)
    (hg : Path R a false n (fun k x => Strip.mult (translatedField (G k x) (W k x).1))) :
    Path R a false n (fun k x => rotateEntry S (G k x) i j (W k x)) :=
  compose (fixed ((smooth_adjoint S).comp (smooth_slot S i)) hw hz)
    (compose hg (slot S j hw hz))

end Corner.OperatorJets
