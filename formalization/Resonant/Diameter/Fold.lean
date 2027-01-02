module
public import Resonant.Diameter.Mirror
@[expose] public noncomputable section
namespace Corner.Diameter
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical RealInnerProductSpace ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 390000
variable {n : ℕ} {x y z u : E n} {K S T : Set (E n)} {a b c t r R : ℝ}

def Span (K : Set (E n)) (R : ℝ) := ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ R

namespace Mirror
variable (M : Mirror n)

def polar (K : Set (E n)) := M.fold '' K ∪ (K ∩ M.flip ⁻¹' K)

lemma compact (hk : IsCompact K) : IsCompact (M.polar K) :=
  (hk.image M.fold_cont).union (hk.inter_right (hk.isClosed.preimage M.flip_cont))

lemma span (hk : Span K R) : Span (M.polar K) R := by
  have aux (x) (hx : x ∈ K) (y) (hy : y ∈ K ∩ M.flip ⁻¹' K) : dist (M.fold x) y ≤ R := by
    rcases le_total (M.side x) 0 with he|he
    · rw [M.fold_left he]
      exact hk x hx y hy.1
    rw [M.fold_right he,← M.isometry.dist_eq, M.flip_flip]
    exact hk _ hx _ hy.2
  rintro _ (⟨x,hx,rfl⟩|hx) _ (⟨y,hy,rfl⟩|hy)
  · exact (M.fold_dist x y).trans (hk _ hx _ hy)
  · exact aux x hx _ hy
  · exact (dist_comm ..).trans_le (aux y hy _ hx)
  exact hk _ hx.1 _ hy.1

lemma contained (hk : K ⊆ closedBall 0 R) : M.polar K ⊆ closedBall 0 R := by
  rintro _ (⟨x,hx,rfl⟩|hx)
  · simpa only [mem_closedBall,dist_zero_right] using (M.fold_norm x).trans
      (show ‖x‖ ≤ R by simpa only [mem_closedBall,dist_zero_right] using hk hx)
  exact hk hx.1

def moved (K : Set (E n)) := {x | 0 < M.side x ∧ M.flip x ∉ K}

lemma moved_open (hk : IsClosed K) : IsOpen (M.moved K) :=
  (isOpen_lt continuous_const M.side_cont).inter (hk.isOpen_compl.preimage M.flip_cont)

lemma stationary (hx : x ∈ K) (he : x ∉ M.moved K) : x ∈ M.polar K := by
  by_cases hp : 0 < M.side x
  · exact Or.inr ⟨hx,by_contra fun hn => he ⟨hp,hn⟩⟩
  exact Or.inl ⟨x,hx,M.fold_left (le_of_not_gt hp)⟩

lemma transport (hx : x ∈ K) (he : x ∈ M.moved K) : M.flip x ∈ M.polar K :=
  Or.inl ⟨x,hx,M.fold_right he.1.le⟩

lemma inward (he : x ∈ M.moved K) (hx : x ∈ closedBall 0 R) :
    M.flip x ∈ closedBall 0 R := by
  rw [mem_closedBall,dist_zero_right,← M.fold_right he.1.le]
  exact (M.fold_norm _).trans (by simpa only [mem_closedBall,dist_zero_right] using hx)

end Mirror


end Corner.Diameter
