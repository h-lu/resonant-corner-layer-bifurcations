module
public import Resonant.ParamTrace.Product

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

def grad (B : Base N) (F : Y → Field N) (j : Fin N) (t : Y) :=
  Away.trace B (dir (F t) j)

omit [FiniteDimensional ℝ Y] in
lemma Lift.slice (he : Lift B I F G) (ht : t ∈ I) : Smooth B.d.closed (F t) :=
  fun x hx => ((he t ht).2 x hx).comp (f := fun z => (t,z)) x
    (contDiffAt_const.prodMk contDiffAt_id)

omit [FiniteDimensional ℝ Y] in
lemma Lift.grad (he : Lift B I F G) (j : Fin N) :
    Lift B I (fun t => dir (F t) j) (ParamTrace.grad B F j) := by
  intro t ht
  refine ⟨trace_eq B (dir_smooth (he.slice ht) j),fun x hx => ?_⟩
  have h : ContDiffAt ℝ ∞ (Function.uncurry (fun p : Y × E N => F p.1)) ((t,x),x) :=
    ((he t ht).2 x hx).comp (f := fun p : (Y × E N) × E N => (p.1.1,p.2)) ((t,x),x)
      (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  exact (h.fderiv (g := Prod.snd) (m := ∞) contDiffAt_snd (by simp)).clm_apply contDiffAt_const

lemma Lift.exchange (he : Lift B I F G) (ht : t ∈ I) (j : Fin N) (v : Y) :
    fderiv ℝ (ParamTrace.grad B F j) t v =
      ParamTrace.grad B (fun y x => front F y x v) j t := by
  ext x
  refine (((he.grad j).diff v _ ht).1 x).symm.trans (Eq.trans ?_
    (((he.diff v).grad j _ ht).1 x))
  exact (NormalODE.mixed_symm (u := Function.uncurry F)
    (((he t ht).2 x x.2).of_le (by simp)) v (standard j)).symm

lemma gradient (he : ∀ᶠ i in R.l, τ i ∈ A i ∧ Lift B (A i) (U i) (V i))
    (hv : Fields R τ b n (k+1) V) (j : Fin N) :
    Fields R τ b n k (fun i => grad B (U i) j) := by
  induction n generalizing U V with
  | zero =>
    have h : Away.Jets R b (k+1) (fun i => V i (τ i)) := hv.val
    obtain ⟨_,p,hp,hq⟩ := h
    exact ⟨he.mono fun _ hi => (hi.2.grad j).smooth.contDiffAt ((A _).isOpen.mem_nhds hi.1),
      (hq j).congr ((he.and hp).mono fun _ hi =>
        congrFun ((trace_grad (hi.1.2.slice hi.1.1) (hi.1.2 _ hi.1.1).1).unique hi.2) j)⟩
  | succ n ih =>
    apply (ih he hv.down).build
    intro v h
    refine (ih (U := fun i t x => front (U i) t x (v i))
      (he.mono fun i hi => ⟨hi.1,hi.2.diff (v i)⟩) (hv.next h)).congr ?_
    filter_upwards [he] with i hi
    exact ((A i).isOpen.eventually_mem hi.1).mono fun _ ht => hi.2.exchange ht j (v i)



def lap (B : Base N) (F : Y → Field N) (t : Y) :=
  ∑ j : Fin N, grad B (fun y => dir (F y) j) j t

omit [FiniteDimensional ℝ Y] in
lemma Lift.laplacian (he : Lift B I F G) :
    Lift B I (fun y => Lap (F y)) (lap B F) := by
  intro t ht
  have hd (j : Fin N) := ((he.grad j).grad j) t ht
  constructor
  · intro x
    change Lap (F t) x = _
    rw [Up.lap_d (f := F t) (((he.slice ht) x x.2).of_le (by simp)),lap,
      ContinuousMap.sum_apply]
    exact Finset.sum_congr rfl fun j _ => (hd j).1 x
  intro x hx
  have hh : (fun z : Y × E N => Lap (F z.1) z.2) =ᶠ[𝓝 (t,x)]
      fun z => ∑ j, dir (dir (F z.1) j) j z.2 := by
    filter_upwards [(((he t ht).2 x hx).of_le (show (2:ℕ∞ω) ≤ ∞ by simp)).eventually
      (by simp)] with z hz
    exact UC.lap (hz.comp (f := fun u => (z.1,u)) z.2 (contDiffAt_const.prodMk contDiffAt_id))
  refine ContDiffAt.congr_of_eventuallyEq ?_ hh
  exact ContDiffAt.sum (fun j _ => (hd j).2 x hx)

omit [FiniteDimensional ℝ Y] in
lemma sum {α : Type} (s : Finset α) {u : α → ι → Y → X B}
    (hu : ∀ a, Fields R τ b n k (u a)) :
    Fields R τ b n k (fun i y => ∑ a ∈ s, u a i y) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact Run.fixed (zero_jets B R b k)
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hu i).add ih

lemma laplacian (he : ∀ᶠ i in R.l, τ i ∈ A i ∧ Lift B (A i) (U i) (V i))
    (hv : Fields R τ b n (k+2) V) :
    Fields R τ b n k (fun i => lap B (U i)) := by
  apply sum Finset.univ (u := fun j i => grad B (fun y => dir (U i y) j) j)
  intro j
  exact gradient (he.mono fun _ hi => ⟨hi.1,hi.2.grad j⟩) (gradient he hv j) j


end Corner.ParamTrace
