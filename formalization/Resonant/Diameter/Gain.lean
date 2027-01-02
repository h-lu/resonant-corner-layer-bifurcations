module
public import Resonant.Diameter.Fold
@[expose] public noncomputable section
namespace Corner.Diameter
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical RealInnerProductSpace ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 390000
variable {n : ℕ} {x y z u : E n} {K S T : Set (E n)} {a b c t r R : ℝ}

namespace Mirror
variable (M : Mirror n)

lemma transport_le (hk : IsClosed K) (hs : MeasurableSet S) (h : S ⊆ K)
    (h₁ : S \ M.moved K ⊆ T) (h₂ : ∀ x ∈ S ∩ M.moved K, M.flip x ∈ T) :
    volume S ≤ volume (M.polar K ∩ T) := by
  have hm := (M.moved_open hk).measurableSet
  have hd : Disjoint (S \ M.moved K) (M.flip '' (S ∩ M.moved K)) := by
    apply disjoint_left.mpr
    rintro _ hx ⟨x,he,rfl⟩
    exact he.2.2 (h hx.1)
  rw [← measure_sdiff_add_inter S hm,← M.volume_image (S ∩ M.moved K),
    ← measure_union' hd (hs.diff hm)]
  apply measure_mono
  rintro _ (hx|⟨x,hx,rfl⟩)
  · exact ⟨M.stationary (h hx.1) hx.2,h₁ hx⟩
  exact ⟨M.transport (h hx.1) hx.2,h₂ x hx⟩

lemma volume_le (hk : IsClosed K) : volume K ≤ volume (M.polar K) := by
  simpa using M.transport_le (S := K) (T := univ) hk hk.measurableSet
    Subset.rfl (subset_univ _) (fun _ _ => mem_univ _)

lemma improve (hk : IsCompact K) (hs : MeasurableSet S) (hp : 0 < volume S)
    (hS : S ⊆ K \ closedBall 0 r) (he : S ⊆ M.moved K)
    (hi : MapsTo M.flip S (closedBall 0 r)) :
    volume (K ∩ closedBall 0 r) < volume (M.polar K ∩ closedBall 0 r) := by
  have hm := hk.measurableSet.inter (measurableSet_closedBall (x := 0) (ε := r))
  have hd : Disjoint (K ∩ closedBall 0 r) S :=
    disjoint_left.mpr fun _ hx hy => (hS hy).2 hx.2
  apply lt_of_lt_of_le (ENNReal.lt_add_right
    (ne_top_of_le_ne_top hk.measure_lt_top.ne (measure_mono inter_subset_left)) hp.ne')
  rw [← measure_union hd hs]
  refine M.transport_le hk.isClosed (hm.union hs)
    (union_subset inter_subset_left (hS.trans sdiff_subset)) ?_ ?_
  · rintro x ⟨hx,hx'⟩
    exact hx.elim (fun h => h.2) fun h => (hx' (he h)).elim
  rintro x ⟨hx,hx'⟩
  exact hx.elim (fun h => M.inward hx' h.2) fun h => hi h

end Mirror


end Corner.Diameter
