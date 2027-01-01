module
public import Resonant.Smooth.Blocks

@[expose] public noncomputable section
namespace Corner.Up
open Set Filter MeasureTheory Topology Metric TopologicalSpace TauCeti TauCeti.PDE
  Elliptic Flatten Physical
open scoped ContDiff RealInnerProductSpace NNReal Distributions
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N n : ℕ} {d : Data N} {hd : Geometry d} {O : Opens (E N)} {Ω : Set (E N)}
variable {x y e v a : E N} {r s : ℝ} {f g u V : Field N} {F Φ : E N → E N}


namespace Blocks

def rows (n : ℕ) : Row n := Nat.strongRecOn (motive := Row) n fun k prev =>
  (good_exists k (1 - ∑ i : Fin k, (prev i.val i.isLt).moment k)).choose

lemma rows_good (n : ℕ) :
    (rows n).Good (1 - ∑ i : Fin n, (rows i.val).moment n) := by
  unfold rows
  rw [Nat.strongRecOn_eq]
  exact (good_exists _ _).choose_spec

abbrev Index := (n : ℕ) × Fin (n+1)

def rate (a : Index) := (rows a.1).b a.2
def weight (k : ℕ) (a : Index) := (rows a.1).term k a.2

lemma rate_bound (a : Index) : rate a ≤ -((a.1:ℝ)+1) := (rows_good _).1 _
lemma rate_neg (a : Index) : rate a < 0 := (rate_bound a).trans_lt (by have := Nat.cast_nonneg (α := ℝ) a.1; linarith)

lemma weight_step (k) (a : Index) : weight (k+1) a = weight k a * rate a := by
  simp [weight,rate,Row.term,pow_succ,mul_assoc]

lemma absolute (k : ℕ) : Summable (fun a => ‖weight k a‖) := by
  refine (summable_sigma_of_nonneg (fun a => norm_nonneg (weight k a))).mpr
    ⟨fun _ => (hasSum_fintype _).summable,?_⟩
  simp_rw [tsum_fintype]
  refine Summable.of_norm_bounded_eventually_nat
    (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)) ?_
  filter_upwards [eventually_gt_atTop k] with n hn
  rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)]
  exact ((rows_good n).2.1 k hn).2

lemma moments (k : ℕ) : ∑' a, weight k a = 1 := by
  rw [(absolute k).of_norm.tsum_sigma]
  simp_rw [tsum_fintype]
  change (∑' n, (rows n).moment k) = 1
  rw [tsum_eq_sum (s := Finset.range (k+1)),Finset.sum_range_succ,(rows_good k).2.2,
    ← Fin.sum_univ_eq_sum_range]
  · ring
  · intro n hn
    exact ((rows_good n).2.1 _ (lt_of_not_ge fun h => hn (Finset.mem_range.mpr
      (Nat.lt_succ_of_le h)))).1

def initial (n : ℕ) : Finset Index := (Finset.range n).sigma (fun _ => Finset.univ)
lemma initial_iff (n) (a : Index) : a ∈ initial n ↔ a.1 < n := by
  simp [initial]

end Blocks

end Corner.Up

