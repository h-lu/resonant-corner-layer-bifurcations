module
public import Resonant.ShapeGraph.Track

@[expose] public noncomputable section
namespace Corner.ShapeGraph
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Crossing
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {F G : ℝ → Line} {f g : Line} {a b x y h c r s t C A B ε δ ρ η : ℝ} {n m j i : ℕ}
open Centers
variable {K : Set ℝ} {H : Line} {U : ℝ → Levels} {Y : ℝ → Cylinder}
  {W : ℝ → Traveling} {P : Revolution} {σ τ : Bool} {l k d q : ℕ} {z u w : ℝ}


lemma Track.before (T : Track K A r ε δ n m F H) (hx : x ∈ K) (ht : t ∈ Ioo 0 ε)
    (hlt : t < H x) : F x t < 0 := by
  obtain ⟨u,w,h⟩ := T.crosses x hx
  obtain ⟨hh,hz,_⟩ := T.point x hx
  have hs := h.inside hh hz
  rcases le_total t u with ht'|ht'
  · exact h.neg _ ht ht'
  exact (h.strict ⟨ht',hlt.le.trans hs.2.le⟩ (Ioo_subset_Icc_self hs) hlt).trans_eq hz

lemma Track.after (T : Track K A r ε δ n m F H) (hx : x ∈ K) (ht : t ∈ Ioo 0 ε)
    (hlt : H x < t) : 0 < F x t := by
  obtain ⟨u,w,h⟩ := T.crosses x hx
  obtain ⟨hh,hz,_⟩ := T.point x hx
  have hs := h.inside hh hz
  rcases le_total w t with ht'|ht'
  · exact h.pos _ ht ht'
  exact hz.symm.trans_lt (h.strict (Ioo_subset_Icc_self hs) ⟨hs.1.le.trans hlt.le,ht'⟩ hlt)

lemma Info.fixed (I : Info K A r C ε n m F) (ht : t ∈ Ioo 0 ε) :
    LocallyLipschitzOn K (fun x => F x t) := by
  intro x hx
  obtain ⟨D,s,hs,hl⟩ := I.lip (show (x,t) ∈ K ×ˢ Ioo 0 ε from ⟨hx,ht⟩)
  have hu : Tendsto (fun y => (y,t)) (𝓝[K] x) (𝓝[K ×ˢ Ioo 0 ε] (x,t)) :=
    (show ContinuousWithinAt (fun y => (y,t)) K x by fun_prop).tendsto_nhdsWithin
      (fun _ hy => ⟨hy,ht⟩)
  refine ⟨D,_,hu hs,LipschitzOnWith.of_dist_le_mul fun y hy z hz => ?_⟩
  simpa [Prod.dist_eq] using hl.dist_le_mul (y,t) hy (z,t) hz

lemma Track.continuous (T : Track K A r ε δ n m F H) (I : Info K A r C ε n m F) :
    ContinuousOn H K := by
  intro x hx
  have hh := (T.point x hx).1
  refine tendsto_order.mpr ⟨fun t ht => ?_,fun t ht => ?_⟩
  · by_cases hp : 0 < t
    · have hs : t ∈ Ioo 0 ε := ⟨hp,ht.trans hh.2⟩
      have hu := ((I.fixed hs).continuousOn x hx).eventually (gt_mem_nhds (T.before hx hs ht))
      filter_upwards [eventually_mem_nhdsWithin,hu] with y hy he
      rcases lt_trichotomy t (H y) with h|h|h
      · exact h
      · exact False.elim ((ne_of_lt he) (h ▸ (T.point y hy).2.1))
      exact False.elim ((T.after hy hs h).not_gt he)
    exact eventually_mem_nhdsWithin.mono fun y hy => (le_of_not_gt hp).trans_lt (T.point y hy).1.1
  by_cases hp : t < ε
  · have hs : t ∈ Ioo 0 ε := ⟨hh.1.trans ht,hp⟩
    have hu := ((I.fixed hs).continuousOn x hx).eventually (lt_mem_nhds (T.after hx hs ht))
    filter_upwards [eventually_mem_nhdsWithin,hu] with y hy he
    rcases lt_trichotomy (H y) t with h|h|h
    · exact h
    · exact False.elim ((ne_of_gt he) (h ▸ (T.point y hy).2.1))
    exact False.elim ((T.before hy hs h).not_gt he)
  exact eventually_mem_nhdsWithin.mono fun y hy => (T.point y hy).1.2.trans_le (le_of_not_gt hp)


end Corner.ShapeGraph
