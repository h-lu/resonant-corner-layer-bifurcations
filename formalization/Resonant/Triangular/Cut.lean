module
public import Resonant.Pencil.Plane

@[expose] public noncomputable section
namespace Corner.Triangular
open Finset
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {X R : Type*} [AddCommMonoid X] [Semiring R] [Module R X] {n m i j : ℕ} {h : R}


def eval (n : ℕ) (h : R) (f : ℕ → X) := ∑ i ∈ range n, h^i • f i

def diagonal (f : ℕ → ℕ → X) (m : ℕ) := ∑ i ∈ range (m+1), f i (m-i)

def high (n : ℕ) (h : R) (f : ℕ → ℕ → X) :=
  ∑ i ∈ range n, ∑ j ∈ range n, if n ≤ i+j then h^(i+j-n) • f i j else 0

lemma collect (hm : m < n) (f : ℕ → ℕ → X) :
    (∑ i ∈ range n, ∑ j ∈ range n, if i+j = m then f i j else 0) = diagonal f m := by
  refine Eq.trans (b := ∑ i ∈ range n, if i ≤ m then f i (m-i) else 0) (sum_congr rfl ?_) ?_
  · intro i _
    by_cases hi : i ≤ m
    · rw [ite_eq_left hi,sum_eq_single_of_mem (m-i) (mem_range.mpr (by omega))]
      · rw [ite_eq_left (by omega)]
      intro j _ hj
      rw [ite_eq_right (by omega)]
    rw [ite_eq_right hi]
    exact sum_eq_zero fun j _ => ite_eq_right (by omega)
  rw [← sum_filter,diagonal]
  congr 1
  ext
  simp only [mem_filter,mem_range]
  omega

lemma lower (n : ℕ) (h : R) (f : ℕ → ℕ → X) :
    eval n h (diagonal f) =
      ∑ i ∈ range n, ∑ j ∈ range n, if i+j < n then h^(i+j) • f i j else 0 := by
  have ht (i j : ℕ) :
      (if i+j < n then h^(i+j) • f i j else 0) =
        ∑ k ∈ range n, h^k • (if i+j = k then f i j else 0) := by
    simp [smul_ite,mem_range]
  simp_rw [ht]
  conv_rhs =>
    arg 2
    ext i
    rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun k hk => ?_
  simp_rw [← Finset.smul_sum]
  rw [collect (mem_range.mp hk)]

theorem separate (n : ℕ) (h : R) (f : ℕ → ℕ → X) :
    (∑ i ∈ range n, ∑ j ∈ range n, h^(i+j) • f i j) =
      eval n h (diagonal f) + h^n • high n h f := by
  rw [lower,high,Finset.smul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [Finset.smul_sum,← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rcases lt_or_ge (i+j) n with hl|hl
  · rw [ite_eq_left hl,ite_eq_right (not_le.mpr hl),smul_zero,add_zero]
  rw [ite_eq_left hl,ite_eq_right (not_lt.mpr hl),zero_add,smul_smul,← pow_add,
    Nat.add_sub_of_le hl]


end Corner.Triangular
