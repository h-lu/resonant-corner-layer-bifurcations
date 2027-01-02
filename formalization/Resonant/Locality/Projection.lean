module
public import Resonant.Locality.Quasi

@[expose] public noncomputable section
namespace Corner.Locality
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
open scoped ContDiff
open MeasureTheory TopologicalSpace Physical Outside Nonlinear Folds Reduce Away
open scoped RealInnerProductSpace
variable {N : ℕ} {d e : Data N} {B B' : Base N} {x y z : E N} {D Ω T : Set (E N)} {U V F G : Family N}
  {v : Normal} {u w f g φ ψ : Field N} {i j k n : ℕ} {a b c h r s t : ℝ}
  {ι : Type} {R : Regime ι} {S : Set ℝ} {α β : ι → ℝ} {Y W : ι → Field N} {p q : ι → X B}


variable {A : Resolution B h u} {A' : Resolution B' h w} {I : Finset ℕ} {m z' : X B}

lemma partial_sq (A : Resolution B h u) (I : Finset ℕ) (m : X B) :
    HasSum (fun i => if i ∈ I then (A.coeff i m)^2 else 0) (∑ i ∈ I, (A.coeff i m)^2) := by
  have hh : ∀ i ∉ I, (if i ∈ I then (A.coeff i m)^2 else 0) = 0 := fun _ hi => by simp [hi]
  have he : (∑ i ∈ I, if i ∈ I then (A.coeff i m)^2 else 0) = ∑ i ∈ I, (A.coeff i m)^2 :=
    Finset.sum_congr rfl fun _ hi => ite_eq_left hi
  rw [← he]
  exact hasSum_sum_of_ne_finset_zero hh

lemma bessel (A : Resolution B h u) (I : Finset ℕ) (m : X B) :
    ∑ i ∈ I, (A.coeff i m)^2 ≤ ‖emb B m‖^2 := by
  refine hasSum_le (fun i => ?_) (partial_sq A I m) (A.sum_sq m)
  split
  · exact le_rfl
  exact sq_nonneg _

lemma project (ha : Acts h A.base m (b • m + z')) (hr : 0 < r)
    (hg : ∀ j ∉ I, r ≤ |A.val j - b|) :
    r^2 * ‖emb B m‖^2 ≤ r^2 * (∑ j ∈ I, (A.coeff j m)^2) + ‖emb B z'‖^2 := by
  refine hasSum_le (fun j => ?_) ((A.sum_sq m).mul_left (r^2))
    (((partial_sq A I m).mul_left (r^2)).add (A.sum_sq z'))
  split
  · exact le_add_of_nonneg_right (sq_nonneg _)
  rename_i hj
  have he := A.diagonal ha j
  rw [map_add,map_smul,smul_eq_mul] at he
  rw [mul_zero,zero_add,show A.coeff j z' = (A.val j - b) * A.coeff j m by linarith only [he],
    mul_pow]
  exact mul_le_mul_of_nonneg_right
    ((pow_le_pow_left₀ hr.le (hg _ hj) 2).trans_eq (sq_abs _)) (sq_nonneg _)

lemma Quasi.project (q : Quasi B h F b φ c) (A : Resolution B h (F h))
    (hr : 0 < r) (hr' : r ≤ 1) (ht : t ≤ 1) (hc : c ≤ r*t)
    (hg : ∀ j ∉ I, r ≤ |A.val j - b|) :
    1 - 2*t ≤ ∑ j ∈ I, (A.coeff j (sample B φ))^2 := by
  have hi := Locality.project (q.action A) hr hg
  have he := pow_le_pow_left₀ (norm_nonneg _) (q.error.trans hc) 2
  rw [mul_pow] at he
  have hh := hi.trans (add_le_add le_rfl he)
  rw [← mul_add] at hh
  have hl := (mul_le_mul_iff_right₀ (pow_pos hr 2)).mp hh
  have hp : 0 ≤ t := nonneg_of_mul_nonneg_right (((abs_nonneg _).trans q.mass).trans hc) hr
  have hz := (le_abs_self _).trans (q.mass.trans (hc.trans (mul_le_of_le_one_left hp hr')))
  linarith only [hl,hz,pow_le_of_le_one hp ht (by decide : (2:ℕ) ≠ 0)]

end Corner.Locality
