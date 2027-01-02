module
public import Resonant.OuterPath.Region

@[expose] public noncomputable section
namespace Corner.OuterPath
open Set Filter Topology Metric MeasureTheory TopologicalSpace TauCeti
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Outside RefBuild Mobile Shore Sample NormalODE
variable {N : ℕ} {d e : Data N} {x y : E N} {s t r : ℝ} {i j k m : ℕ}
    {p q g : Field N} {ι κ X Y Z : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
variable {c : Sample.Path N} {z : ℝ × E N}
    {F : Slow N X} {G : Slow N Y} {A B : Slow N ℝ}
    {W H : Profile N} {V : Line}
variable {M : Setup N} {b : ι → Spot M.P}


def Far (M : Setup N) (p : Spot M.P) := p.x ∈ M.distant p.c.base.d

/-- Joint smoothness is retained on the full complement of the surface.
Only the distant closed subset is used in the uniform bounds. -/
structure Stable (M : Setup N) (F : Slow N X) : Prop where
  joint : ∀ c : Sample.Path N, c.base.d ∈ M.P.S → ∀ z : ℝ × E N,
    z.2 ∈ off c.base.d → ContDiffAt ℝ ∞ (along F c) z
  bound : ∀ {ι : Type} {b : ι → Spot M.P}, (∀ i, Far M (b i)) → Seen b F

namespace Stable

lemma smooth (h : Stable M F) (hc : c.base.d ∈ M.P.S) (t : ℝ) (hx : x ∈ off c.base.d) :
    ContDiffAt ℝ ∞ (F (c.run t)) x := space_at (h.joint c hc (t,x) hx)

lemma pair (h : Stable M F) (hg : Stable M G) :
    Stable M (fun a x => (F a x,G a x)) :=
  ⟨fun c hc z hz => (h.joint c hc z hz).prodMk (hg.joint c hc z hz),
    fun hb => (h.bound hb).pair (hg.bound hb)⟩

lemma post [FiniteDimensional ℝ X] (h : Stable M F) {f : X → Y} (hf : ContDiff ℝ ∞ f) :
    Stable M (fun a => f ∘ F a) :=
  ⟨fun c hc z hz => hf.contDiffAt.comp _ (h.joint c hc z hz),
    fun hb => (h.bound hb).post hf⟩

lemma diff [FiniteDimensional ℝ X] (h : Stable M F) : Stable M (spatial F) :=
  ⟨fun c hc z hz => spatial_reg (h.joint c hc z hz),fun hb => (h.bound hb).diff⟩

lemma dir [FiniteDimensional ℝ X] (h : Stable M F) (u : E N) :
    Stable M (fun a x => fderiv ℝ (F a) x u) :=
  h.diff.post (ContinuousLinearMap.apply ℝ X u).contDiff

lemma grad (h : Stable M A) : Stable M (fun a => gradient (A a)) :=
  h.diff.post (InnerProductSpace.toDual ℝ (E N)).symm.contDiff

lemma plus (h : Stable M A) (h' : Stable M B) : Stable M (A+B) :=
  (h.pair h').post (f := fun z : ℝ × ℝ => z.1+z.2) (contDiff_fst.add contDiff_snd)

lemma sub (h : Stable M A) (h' : Stable M B) : Stable M (A-B) :=
  (h.pair h').post (f := fun z : ℝ × ℝ => z.1-z.2) (contDiff_fst.sub contDiff_snd)

lemma mul (h : Stable M A) (h' : Stable M B) : Stable M (A*B) :=
  (h.pair h').post (f := fun z : ℝ × ℝ => z.1*z.2) (contDiff_fst.mul contDiff_snd)

lemma const (M : Setup N) (y : X) : Stable M (fun _ _ => y) :=
  ⟨fun _ _ _ _ => contDiffAt_const,fun _ => Tame.const y _⟩

lemma lap (h : Stable M A) : Stable M (fun a => Lap (A a)) := by
  let L := fun J : E N →L[ℝ] E N →L[ℝ] ℝ =>
    ∑ i : Fin N, J (RefBuild.axis i) (RefBuild.axis i)
  have hl : ContDiff ℝ ∞ L :=
    ContDiff.sum fun _ _ => (contDiff_id.clm_apply contDiff_const).clm_apply contDiff_const
  have he (a) : Lap (A a) = L ∘ spatial (spatial A) a := by
    ext z
    rw [Lap,InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _
      (EuclideanSpace.basisFun (Fin N) ℝ)]
    exact Finset.sum_congr rfl fun j _ => by rw [iteratedFDeriv_two_apply]; simp [RefBuild.axis,spatial]
  simp_rw [he]
  exact h.diff.diff.post hl

end Stable

lemma split_seen {π : ι → Prop}
    (h : Seen (b ∘ Subtype.val (p := π)) F)
    (h' : Seen (b ∘ Subtype.val (p := fun i => ¬ π i)) F) : Seen b F := by
  refine ⟨fun i => ?_,fun k => ?_⟩
  · by_cases hi : π i
    · exact h.tame.smooth ⟨i,hi⟩
    exact h'.tame.smooth ⟨i,hi⟩
  obtain ⟨C,hC,hc⟩ := h.tame.bound k
  obtain ⟨D,hD,hd⟩ := h'.tame.bound k
  refine ⟨max C D,by positivity,fun i => ?_⟩
  by_cases hi : π i
  · exact (hc ⟨i,hi⟩).trans (le_max_left ..)
  exact (hd ⟨i,hi⟩).trans (le_max_right ..)


end Corner.OuterPath
