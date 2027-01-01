module
public import Resonant.Diameter.Lower
@[expose] public noncomputable section
namespace Corner.Diameter
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical RealInnerProductSpace ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 390000
variable {n : ℕ} {x y z u : E n} {K S T : Set (E n)} {a b c t r R : ℝ}
open MeasureTheory.Measure
variable {μ : Measure (E n)} [μ.IsAddHaarMeasure]

def disks (n : ℕ) (p : E n × ℝ) := closedBall p.1 p.2
def allowed (n : ℕ) (δ : ℝ) :=
  {p : E n × ℝ | 0 < p.2 ∧ 2*p.2 ≤ δ ∧ disks n p ⊆ unit n}

lemma balls (x : E n) (r : ℝ) : ediam (closedBall x r) ≤ ENNReal.ofReal (2*r) := by
  apply ediam_le
  intro y hy z hz
  rw [edist_dist,two_mul]
  exact ENNReal.ofReal_le_ofReal ((dist_triangle_right y z x).trans (add_le_add hy hz))

lemma triple (μ : Measure (E n)) [μ.IsAddHaarMeasure] (x : E n) (hr : 0 < r) :
    μ (closedBall x (3*r)) ≤ ((3:ℝ≥0)^n : ℝ≥0) * μ (closedBall x r) := by
  rw [addHaar_closedBall_mul μ _ (by norm_num : (0:ℝ) ≤ 3) hr.le,addHaar_closedBall_center μ x r]
  simp [E]

lemma fine {δ : ℝ} (hδ : 0 < δ) (hx : x ∈ unit n) (hr : 0 < r) :
    ∃ p ∈ allowed n δ, p.2 ≤ r ∧ p.1 = x := by
  obtain ⟨s,hs,ht⟩ := nhds_basis_closedBall.mem_iff.mp (isOpen_ball.mem_nhds hx)
  let t := min s (min (δ/2) r)
  have he : t ≤ min (δ/2) r := min_le_right .. 
  exact ⟨(x,t),⟨lt_min hs (lt_min (half_pos hδ) hr),by
    change 2*t ≤ δ
    linarith [he.trans (min_le_left ..)],
    (closedBall_subset_closedBall (min_le_left ..)).trans ht⟩,he.trans (min_le_right ..),rfl⟩

lemma packing {δ : ℝ} (hδ : 0 < δ) :
    ∃ A ⊆ allowed n δ, A.Countable ∧ A.PairwiseDisjoint (disks n) ∧
      μH[(n:ℝ)] (unit n \ ⋃ p ∈ A, disks n p) = 0 := by
  refine Vitali.exists_disjoint_covering_ae _ (unit n) (allowed n δ) (3^n)
    Prod.snd Prod.fst (disks n) (fun _ _ => Subset.rfl) ?_ ?_
    (fun _ _ => isClosed_closedBall) (fun _ hx _ hr => fine hδ hx hr)
  · exact fun p hp => triple _ p.1 hp.1
  exact fun p hp => ⟨p.1,mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds _ hp.1)⟩


end Corner.Diameter
