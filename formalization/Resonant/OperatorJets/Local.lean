module
public import Resonant.OperatorJets.Uniform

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

variable [FiniteDimensional ℝ X]

def Local (G : X → Strip.Plane → ℝ) (x : X) := ∃ r, OpTime.Local G r x

lemma extend {G : X → Strip.Plane → ℝ} (h : Local G x) :
    ∃ V, Orbit.Uniform V ∧ G =ᶠ[𝓝 x] V := by
  obtain ⟨_,ht⟩ := h
  obtain ⟨V,hv,he⟩ := ht.extend
  exact ⟨V,hv.uniform,he⟩

lemma smooth {G : X → Strip.Plane → ℝ} (h : Local G x) :
    ContDiffAt ℝ ∞ (fun y => Strip.mult (G y)) x := by
  obtain ⟨V,hv,he⟩ := extend h
  exact hv.mult.contDiffAt.congr_of_eventuallyEq (he.mono fun _ hi => congrArg Strip.mult hi)

lemma mult_path (hs : ∀ᶠ i in R.l, Local (U i) (a i))
    (h : ∀ p : ι → Strip.Plane, Path R a b n (fun i x => U i x (p i))) :
    Path R a b n (fun i x => Strip.mult (U i x)) := by
  have ht (i : ι) : ∃ V, Orbit.Uniform V ∧ (Local (U i) (a i) → U i =ᶠ[𝓝 (a i)] V) := by
    by_cases hi : Local (U i) (a i)
    · obtain ⟨V,hv,he⟩ := extend hi
      exact ⟨V,hv,fun _ => he⟩
    have hz : OpTime.Supported (fun (_ : X) (_ : Strip.Plane) => (0:ℝ)) 0 :=
      ⟨contDiff_const,fun _ _ _ => rfl,fun _ _ _ => rfl⟩
    exact ⟨_,hz.uniform,fun hh => (hi hh).elim⟩
  choose V hv he using ht
  have hh (p : ι → Strip.Plane) : Path R a b n (fun i x => V i x (p i)) := by
    apply (h p).congr
    filter_upwards [hs] with i hi
    filter_upwards [he i hi] with x hx
    rw [hx]
  apply (uniform hv hh).congr
  filter_upwards [hs] with i hi
  filter_upwards [he i hi] with x hx
  rw [hx]

omit [FiniteDimensional ℝ X] in
lemma local_translate {G : Strip.Plane → Strip.Plane → ℝ}
    {d e : X → Strip.Plane} (h : Local G (d x)) (hd : ContourJets.Regular d x)
    (he : ContourJets.Regular e x) :
    Local (fun y p => G (d y) (e y + p)) x := by
  obtain ⟨r,hr⟩ := h
  refine ⟨r + (|(e x).1|+1),?_⟩
  filter_upwards [hd.self_of_nhds.continuousAt.eventually hr,hd,he,
    he.self_of_nhds.continuousAt.fst.abs.eventually (gt_mem_nhds (lt_add_one _))]
    with y hy hd he hh
  refine ⟨fun p => ?_,fun z s => ?_,fun p hp => hy.2.2 _ ?_⟩
  · exact (hy.1 (e y+p)).comp (f := fun q : X × Strip.Plane => (d q.1,e q.1+q.2))
      (y,p) ((hd.comp _ contDiffAt_fst).prodMk ((he.comp _ contDiffAt_fst).add contDiffAt_snd))
  · change G (d y) ((e y).1+z,(e y).2+(s+period)) = _
    rw [← add_assoc]
    exact hy.2.1 _ _
  have hu := abs_add_le (-((e y).1)) ((e y).1+p.1)
  rw [neg_add_cancel_left,abs_neg] at hu
  change r < |(e y).1+p.1|
  linarith only [hu,hh,hp]

end Corner.OperatorJets
