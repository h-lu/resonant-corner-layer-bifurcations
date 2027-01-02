module
public import Resonant.ShellPerturb.Compare

@[expose] public noncomputable section
namespace Corner.ShellPerturb
open Set Filter Topology Metric MeasureTheory
open scoped Classical ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 350000
open Physical Nonlinear Folds Reduce Locality
variable {N i j k l n m : ℕ} {d e : Data N} {B B' : Base N} {v : Normal}
  {a b c r s t ε δ μ h C M : ℝ} {φ ψ u w p q z : Field N} {F G R U : Family N}
  {x y : E N} {J : Finset ℕ}

variable {A : Resolution B h u} {y₀ z₀ w₀ : X B}


lemma outside_bound (T : Part A {μ} n) (ha : Acts h A.base y₀ (b • y₀ + z₀))
    (hr : 0 < r) (hg : ∀ j, A.val j ≠ μ → r ≤ |A.val j - b|) :
    r * ‖emb B (T.rest y₀)‖ ≤ ‖emb B z₀‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [mul_pow]
  refine hasSum_le (fun j => ?_) ((A.sum_sq (T.rest y₀)).mul_left (r^2)) (A.sum_sq z₀)
  by_cases hj : A.val j ∈ ({μ} : Set ℝ)
  · rw [T.get_zero (T.get_rest _) hj]
    simpa using sq_nonneg (A.coeff j z₀)
  have he := A.diagonal ha j
  rw [map_add,map_smul,smul_eq_mul] at he
  rw [T.rest_out _ hj,show A.coeff j z₀ = (A.val j-b)*A.coeff j y₀ by linarith only [he],mul_pow]
  exact mul_le_mul_of_nonneg_right
    ((pow_le_pow_left₀ hr.le (hg _ hj) 2).trans_eq (_root_.sq_abs _)) (sq_nonneg _)

lemma cut_acts (T : Part A {μ} n) (y₀ : X B) :
    Acts h A.base (T.cut y₀) (μ • T.cut y₀) := by
  have he : T.image (T.get y₀) = μ • T.cut y₀ := by
    rw [T.image_apply,T.cut_apply,T.put_apply,Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show A.val (T.ix i) = μ from T.mem i,smul_comm]
  rw [← he,T.cut_apply]
  exact T.acts _

lemma orthogonal (T : Part A {μ} n) (ha : Acts h A.base w₀ (μ • w₀)) (y₀ : X B) :
    pair B (T.rest y₀) w₀ = 0 := by
  have hs := A.parseval (T.rest y₀) w₀
  have he (i) : A.coeff i (T.rest y₀) * A.coeff i w₀ = 0 := by
    by_cases hi : A.val i ∈ ({μ} : Set ℝ)
    · rw [T.get_zero (T.get_rest _) hi,zero_mul]
    have hv := A.diagonal ha i
    rw [map_smul,smul_eq_mul] at hv
    have hz : (A.val i-μ)*A.coeff i w₀ = 0 := by linarith only [hv]
    rw [(mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hi),mul_zero]
  exact hs.unique (by simp [he])

lemma cut_pair (T : Part A {μ} n) (ha : Acts h A.base w₀ (μ • w₀)) (y₀ : X B) :
    pair B y₀ w₀ = pair B (T.cut y₀) w₀ := by
  have he := orthogonal T ha y₀
  rw [T.rest_apply,map_sub,sub_apply,sub_eq_zero] at he
  exact he


end Corner.ShellPerturb
