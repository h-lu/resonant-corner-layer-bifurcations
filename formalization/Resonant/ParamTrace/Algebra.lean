module
public import Resonant.ParamTrace.Spatial

@[expose] public noncomputable section
namespace Corner.ParamTrace
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 460000
open Physical Nonlinear Folds Reduce Crossing Away Isolate RankOne
open Up
variable {N n k : ℕ} {B : Base N} {x : E N}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  {F : Y → Field N} {G : Y → X B} {t : Y} {I : Opens Y}
open Mixed
variable {ι : Type} {R : Regime ι} {τ : ι → Y} {b : Bool} {A : ι → Opens Y}
  {U : ι → Y → Field N} {V : ι → Y → X B}

variable {F' : Y → Field N} {G' : Y → X B} {a : Y → ℝ}

omit [FiniteDimensional ℝ Y] in
lemma Lift.add (he : Lift B I F G) (hf : Lift B I F' G') :
    Lift B I (fun t => F t + F' t) (fun t => G t + G' t) :=
  fun t ht => ⟨((he t ht).1.add (hf t ht).1),fun x hx =>
    ((he t ht).2 x hx).add ((hf t ht).2 x hx)⟩

omit [FiniteDimensional ℝ Y] in
lemma Lift.sub (he : Lift B I F G) (hf : Lift B I F' G') :
    Lift B I (fun t => F t - F' t) (fun t => G t - G' t) :=
  fun t ht => ⟨((he t ht).1.sub (hf t ht).1),fun x hx =>
    ((he t ht).2 x hx).sub ((hf t ht).2 x hx)⟩

omit [FiniteDimensional ℝ Y] in
lemma Lift.smul (he : Lift B I F G) (ha : ∀ t ∈ I, ContDiffAt ℝ ∞ a t) :
    Lift B I (fun t => a t • F t) (fun t => a t • G t) :=
  fun t ht => ⟨(he t ht).1.smul _,fun x hx =>
    ((ha t ht).comp (t,x) contDiffAt_fst).smul ((he t ht).2 x hx)⟩

omit [FiniteDimensional ℝ Y] in
lemma Lift.sq (he : Lift B I F G) :
    Lift B I (fun t x => F t x ^ 2) (fun t => G t ^ 2) := by
  intro t ht
  refine ⟨fun x => ?_,fun x hx => ((he t ht).2 x hx).pow 2⟩
  change F t x ^ 2 = (G t ^ 2) x
  rw [(he t ht).1 x,ContinuousMap.pow_apply]

omit [FiniteDimensional ℝ Y] in
lemma Lift.congr (he : Lift B I F G) (hs : ∀ t ∈ I, F' t = F t) :
    Lift B I F' G := by
  intro t ht
  refine ⟨(hs t ht).symm ▸ (he t ht).1,fun x hx => ?_⟩
  refine ((he t ht).2 x hx).congr_of_eventuallyEq ?_
  filter_upwards [continuousAt_fst.preimage_mem_nhds (I.isOpen.mem_nhds ht)] with y hy
  exact congrFun (hs y.1 hy) _

omit [FiniteDimensional ℝ Y] in
lemma constant {φ : Field N} (hs : Smooth B.d.closed φ) :
    Lift B I (fun _ => φ) (fun _ => restricted B hs) :=
  fun t _ => ⟨fun _ => rfl,fun x hx => (hs x hx).comp (t,x) contDiffAt_snd⟩


end Corner.ParamTrace
