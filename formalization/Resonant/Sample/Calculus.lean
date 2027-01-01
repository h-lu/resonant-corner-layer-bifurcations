module
public import Resonant.Sample.Point

@[expose] public noncomputable section
namespace Corner.Sample
open Set Filter Topology Metric MeasureTheory TopologicalSpace TauCeti
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Physical Outside RefBuild Mobile Shore
variable {ι κ X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {x : X} {f : X → Y} {g : Y → Z} {a : ι → X} {F : ι → X → Y}
  {G : ι → Y → Z} {H : ι → X → Z} {w : ι → ℝ} {i j k n : ℕ} {C D : ℝ}


namespace Tame

lemma compact {K : Set X} (hc : IsCompact K) (hs : ∀ x ∈ K, ContDiffAt ℝ ∞ f x)
    (ha : ∀ i, a i ∈ K) : Tame a (fun _ => f) := by
  refine ⟨fun i => hs _ (ha i),fun k => ?_⟩
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn (f := iteratedFDeriv ℝ k f)
    (fun _ hx => ((hs _ hx).continuousAt_iteratedFDeriv (by simp)).continuousWithinAt)
  exact ⟨max 1 C,by positivity,fun i => (hC _ (ha i)).trans (le_max_right ..)⟩

lemma fixed [FiniteDimensional ℝ X] (hf : ContDiff ℝ ∞ f)
    (ha : ∃ C > 0, ∀ i, ‖a i‖ ≤ C) : Tame a (fun _ => f) := by
  obtain ⟨C,_,ha⟩ := ha
  exact compact (isCompact_closedBall 0 C) (fun _ _ => hf.contDiffAt)
    (fun i => by rw [mem_closedBall,dist_zero_right]; exact ha i)

lemma const (y : Y) (a : ι → X) : Tame a (fun _ _ => y) := by
  refine ⟨fun _ => contDiffAt_const,fun k => ?_⟩
  by_cases hk : k = 0
  · subst k
    exact ⟨‖y‖+1,by positivity,fun _ => by rw [norm_iteratedFDeriv_zero]; linarith⟩
  simp only [iteratedFDeriv_const_of_ne hk,Pi.zero_apply,norm_zero]
  exact ⟨1,one_pos,fun _ => zero_le_one⟩

lemma post [FiniteDimensional ℝ Y] (h : Tame a F) (hg : ContDiff ℝ ∞ g) :
    Tame a (fun i => g ∘ F i) := (fixed hg h.value).comp h

lemma map {K : Set Y} (h : Tame a F) (hc : IsCompact K)
    (hs : ∀ z ∈ K, ContDiffAt ℝ ∞ g z) (ha : ∀ i, F i (a i) ∈ K) :
    Tame a (fun i => g ∘ F i) := (compact hc hs ha).comp h

lemma eval (h : Tame a F) (e : X) : Tame a (fun i z => fderiv ℝ (F i) z e) := by
  refine ⟨fun i => ((h.smooth i).fderiv_right (by simp)).clm_apply contDiffAt_const,fun k => ?_⟩
  obtain ⟨C,hC,hc⟩ := h.diff.bound k
  refine ⟨‖e‖*C+1,by positivity,fun i => ?_⟩
  refine (norm_iteratedFDeriv_clm_apply_const (c := e) (h.diff.smooth i) (by simp)).trans ?_
  exact le_trans (mul_le_mul_of_nonneg_left (hc i) (norm_nonneg _)) (le_add_of_nonneg_right one_pos.le)

lemma plus [FiniteDimensional ℝ Y] {B : ι → X → Y} (h : Tame a F) (h' : Tame a B) :
    Tame a (F+B) :=
  (h.pair h').post (g := fun z : Y × Y => z.1 + z.2) (contDiff_fst.add contDiff_snd)

lemma minus [FiniteDimensional ℝ Y] {B : ι → X → Y} (h : Tame a F) (h' : Tame a B) :
    Tame a (F-B) :=
  (h.pair h').post (g := fun z : Y × Y => z.1 - z.2) (contDiff_fst.sub contDiff_snd)

lemma mul {F B : ι → X → ℝ} (h : Tame a F) (h' : Tame a B) : Tame a (F*B) :=
  (h.pair h').post (g := fun z : ℝ × ℝ => z.1 * z.2) (contDiff_fst.mul contDiff_snd)

lemma sum [FiniteDimensional ℝ Y] {B : κ → ι → X → Y} {I : Finset κ}
    (h : ∀ j ∈ I, Tame a (B j)) : Tame a (∑ j ∈ I, B j) := by
  induction I using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact const 0 _
  | @insert i I hi ih =>
    rw [Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self ..)).plus (ih fun j hj => h _ (Finset.mem_insert_of_mem hj))

lemma lap {N : ℕ} {F : ι → Field N} {a : ι → E N} (h : Tame a F) :
    Tame a (fun i => Lap (F i)) := by
  let L := fun A : E N →L[ℝ] E N →L[ℝ] ℝ => ∑ j : Fin N, A (axis j) (axis j)
  have hl : ContDiff ℝ ∞ L :=
    ContDiff.sum fun _ _ => (contDiff_id.clm_apply contDiff_const).clm_apply contDiff_const
  refine (h.diff.diff.post hl).congr fun i => .of_forall fun z => ?_
  rw [Lap,InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _
    (EuclideanSpace.basisFun (Fin N) ℝ)]
  exact Finset.sum_congr rfl fun j _ => by rw [iteratedFDeriv_two_apply]; simp [RefBuild.axis]

end Tame


end Corner.Sample
