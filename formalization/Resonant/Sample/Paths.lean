module
public import Resonant.Sample.Sites

@[expose] public noncomputable section
namespace Corner.Sample
open Set Filter Topology Metric MeasureTheory TopologicalSpace TauCeti
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Physical Outside RefBuild Mobile Shore
variable {N : ℕ} {d e : Data N} {x y : E N} {s t r : ℝ} {i j k m : ℕ}
    {p q g : Field N} {ι κ X Y Z : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]


variable {P : Pool N} {b : ι → Spot P} {F : Slow N X} {G : Slow N Y}
  {z : ℝ × E N} {c : Path N}

def Seen (b : ι → Spot P) (F : Slow N X) :=
  Tame (fun i => (b i).point) (fun i => along F (b i).c)

def spatial (F : Slow N X) : Slow N (E N →L[ℝ] X) := fun a => fderiv ℝ (F a)

def restrictSpace (L : ℝ × E N →L[ℝ] X) := L.comp (ContinuousLinearMap.inr ℝ ℝ (E N))

lemma restrict_reg : ContDiff ℝ ∞ (restrictSpace (N := N) (X := X)) :=
  contDiff_id.clm_comp contDiff_const

lemma spatial_eq (hf : ContDiffAt ℝ ∞ (along F c) z) :
    along (spatial F) c =ᶠ[𝓝 z] restrictSpace ∘ fderiv ℝ (along F c) := by
  filter_upwards [(hf.of_le (by simp : (1:ℕ∞ω) ≤ ∞)).eventually (by simp)] with p hp
  have hh : HasFDerivAt (fun x : E N => (p.1,x)) (ContinuousLinearMap.inr ℝ ℝ (E N)) p.2 :=
    (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
  exact (((hp.differentiableAt (by simp)).hasFDerivAt).comp _ hh).fderiv

lemma spatial_reg (hf : ContDiffAt ℝ ∞ (along F c) z) :
    ContDiffAt ℝ ∞ (along (spatial F) c) z :=
  (restrict_reg.contDiffAt.comp _ (hf.fderiv_right (by simp))).congr_of_eventuallyEq
    (spatial_eq hf)

lemma space_at (hf : ContDiffAt ℝ ∞ (along F c) z) :
    ContDiffAt ℝ ∞ (F (c.run z.1)) z.2 :=
  hf.comp (f := fun y => (z.1,y)) z.2 (contDiffAt_const.prodMk contDiffAt_id)

namespace Seen

lemma tame (h : Seen b F) :
    Tame (fun i => (b i).point) (fun i => along F (b i).c) := h

lemma value (h : Seen b F) :
    ∃ C > 0, ∀ i, ‖F (b i).site (b i).x‖ ≤ C := h.tame.value

lemma pair (h : Seen b F) (hg : Seen b G) : Seen b (fun a x => (F a x,G a x)) :=
  h.tame.pair hg.tame

lemma post [FiniteDimensional ℝ X] (h : Seen b F) {f : X → Y} (hf : ContDiff ℝ ∞ f) :
    Seen b (fun a => f ∘ F a) := h.tame.post hf

lemma diff [FiniteDimensional ℝ X] (h : Seen b F) : Seen b (spatial F) :=
  (h.tame.diff.post restrict_reg).congr fun i => spatial_eq (h.tame.smooth i)

lemma mul {F G : Slow N ℝ} (h : Seen b F) (hg : Seen b G) : Seen b (F*G) :=
  h.tame.mul hg.tame

lemma lap {F : Slow N ℝ} (h : Seen b F) : Seen b (fun a => Lap (F a)) := by
  let L := fun A : E N →L[ℝ] E N →L[ℝ] ℝ =>
    ∑ j : Fin N, A (RefBuild.axis j) (RefBuild.axis j)
  have hl : ContDiff ℝ ∞ L :=
    ContDiff.sum fun _ _ => (contDiff_id.clm_apply contDiff_const).clm_apply contDiff_const
  have he (a) : Lap (F a) = L ∘ spatial (spatial F) a := by
    ext z
    rw [Lap,InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _
      (EuclideanSpace.basisFun (Fin N) ℝ)]
    exact Finset.sum_congr rfl fun j _ => by rw [iteratedFDeriv_two_apply]; simp [RefBuild.axis,spatial]
  simp_rw [he]
  exact h.diff.diff.post hl

lemma reindex (h : Seen b F) (σ : κ → ι) : Seen (b ∘ σ) F := h.tame.reindex σ

end Seen


end Corner.Sample
