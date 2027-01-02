module
public import Resonant.WindowSum.Add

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

abbrev Key := ℕ × ℕ

structure Scheme (v : Normal) (Y : Cylinder) (L : Levels) (p : ℝ) where
  z : ℕ → ℕ → ℝ
  ε : ℝ
  pos : 0 < ε
  gap : separated Y L p ε
  power : 10 ≤ p
  center : ∀ δ > (0:ℝ), ∃ j : ℕ, ∀ n m, j ≤ n+m → admissible Y m → 0 < n →
    0 < z n m ∧ |z n m / reference v.a Y.ρ n m - 1| ≤ δ ∧ meanLevel L (z n m) n m = 0

lemma arrange (hv : Calibrated v) (hm : ModelSmooth Y) (hw : Waves v Y L ψ)
    (hl : CentersLaw v Y L) (hs : Separate v Y) (hp : 10 ≤ p) :
    Nonempty (Scheme v Y L p) := by
  obtain ⟨ε,hε,hg⟩ := apart hv hm hw hs hp
  obtain ⟨_,_,z,hz⟩ := hl
  refine ⟨⟨z,ε,hε,hg,hp,fun δ hδ => ?_⟩⟩
  obtain ⟨j,hj⟩ := hz δ hδ
  refine ⟨j,fun n m hn hm h => ?_⟩
  obtain ⟨he,ha,hc,_⟩ := (hj n m hn hm).2.2 h
  exact ⟨he.1,ha,hc⟩

namespace Scheme
variable (S : Scheme v Y L p)

def openAt (u : Key) :=
  S.z u.1 u.2 ∈ Ioo 0 S.ε ∧ Center Y L (S.z u.1 u.2) u.1 u.2

def events (d : Data N) (A : ℝ) (M : ℕ) (θ R : ℝ) (u : Key) : Set ℝ :=
  if S.openAt u then
    region (S.z u.1 u.2) p ∩ singularSet d A M θ R
  else ∅

lemma disjoint (d : Data N) (A : ℝ) (M : ℕ) (θ R : ℝ) :
    Pairwise fun i j => Disjoint (S.events d A M θ R i) (S.events d A M θ R j) := by
  intro i j hij
  unfold events
  split
  · rename_i hi
    split
    · rename_i hj
      exact (S.gap _ hi.1 _ hj.1 _ _ _ _ hi.2 hj.2 hij).mono inter_subset_left inter_subset_left
    exact disjoint_empty _
  exact empty_disjoint _

lemma subset (u : Key) : S.events d A M θ R u ⊆ singularSet d A M θ R := by
  unfold events
  split
  · exact inter_subset_right
  exact empty_subset _

lemma include_local {u : Key} (hu : S.openAt u)
    (ht : region (S.z u.1 u.2) p ⊆ Icc R (2*R)) :
    localSet d A M θ (S.z u.1 u.2) p ⊆ S.events d A M θ R u := by
  rw [events,ite_eq_left hu]
  exact fun _ h => ⟨h.1,ht h.1,h.2⟩

end Scheme

end Corner.WindowSum
