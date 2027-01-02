module
public import Resonant.WindowGap.Disjoint

@[expose] public noncomputable section
namespace Corner.WindowSum
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {v : Normal} {Y : Cylinder} {L : Levels} {ψ : Traveling}
    {N k n m j i M : ℕ} {a b c r s t C A B H p θ ε δ ρ η h x y D : ℝ}
    {d : Data N} {U : Family N} {f : Field N} {σ : Bool}
open Centers MeanWindow SingularPatch
open scoped ENNReal
open WindowGap
variable {ι X : Type} {I : Set ℝ} {V : ι → Set ℝ} {R : ℝ} {z : ℕ → ℕ → ℝ}

lemma partial_sum (hd : Pairwise fun i j => Disjoint (V i) (V j)) (s : Finset ι) :
    ∑ i ∈ s, (V i).encard.toENNReal = (⋃ i ∈ s, V i).encard.toENNReal := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have he : Disjoint (V a) (⋃ i ∈ s, V i) :=
      disjoint_iUnion_right.mpr fun i => disjoint_iUnion_right.mpr fun hi =>
        hd (by intro h; exact ha (h.symm ▸ hi))
    rw [Finset.sum_insert ha,ih,Finset.set_biUnion_insert,encard_union_eq he,ENat.toENNReal_add]

lemma charge (hd : Pairwise fun i j => Disjoint (V i) (V j))
    (hi : ∀ i, V i ⊆ I) : ∑' i, (V i).encard.toENNReal ≤ I.encard.toENNReal := by
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  rw [partial_sum hd]
  exact ENat.toENNReal_mono (encard_le_encard (iUnion₂_subset fun i _ => hi i))

def pool (d : Data N) (A : ℝ) (M : ℕ) (θ R : ℝ) :=
  ENNReal.ofReal (R^(N-1)) * (singularSet d A M θ R).encard.toENNReal

variable [MeasurableSpace X] {μ : Measure X} [Countable ι]
    {W : ι → Set X} {α β : ℝ≥0∞}

/-- The charge of each window is placed on its frequency tile. -/
def total (V : ι → Set ℝ) (W : ι → Set X) (α : ℝ≥0∞) (x : X) :=
  ∑' i, (W i).indicator (fun _ => (V i).encard.toENNReal * α) x

omit [MeasurableSpace X] [Countable ι] in
lemma unit_le (V : ι → Set ℝ) {i : ι} {x : X} (hx : x ∈ W i) :
    (V i).encard.toENNReal * α ≤ total V W α x := by
  unfold total
  refine le_trans ?_ (le_tsum _ i)
  rw [indicator_of_mem hx]

lemma measurable (V : ι → Set ℝ) (hm : ∀ i, MeasurableSet (W i)) :
    Measurable (total V W α) :=
  Measurable.tsum fun i => measurable_const.indicator (hm i)

lemma control (hd : Pairwise fun i j => Disjoint (V i) (V j))
    (hi : ∀ i, V i ⊆ I) (hm : ∀ i, MeasurableSet (W i))
    (ha : ∀ i, α * μ (W i) ≤ β) :
    ∫⁻ x, total V W α x ∂μ ≤ β * I.encard.toENNReal := by
  unfold total
  rw [lintegral_tsum (fun i => (measurable_const.indicator (hm i)).aemeasurable)]
  calc
    _ ≤ ∑' i, β * (V i).encard.toENNReal := by
      refine tsum_le_tsum fun i => ?_
      rw [lintegral_indicator_const (hm i),mul_assoc,mul_comm β]
      exact mul_le_mul_right (ha i) _
    _ ≤ _ := by
      rw [ENNReal.tsum_mul_left]
      exact mul_le_mul_right (charge hd hi) _

end Corner.WindowSum
