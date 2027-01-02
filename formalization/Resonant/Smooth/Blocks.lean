module
public import Resonant.Smooth.Composition

@[expose] public noncomputable section
namespace Corner.Up
open Set Filter MeasureTheory Topology Metric TopologicalSpace TauCeti TauCeti.PDE
  Elliptic Flatten Physical
open scoped ContDiff RealInnerProductSpace NNReal Distributions
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N n : ℕ} {d : Data N} {hd : Geometry d} {O : Opens (E N)} {Ω : Set (E N)}
variable {x y e v a : E N} {r s : ℝ} {f g u V : Field N} {F Φ : E N → E N}


/-! Finite correction rows for the extension across a hyperplane.
The nth row has vanishing moments of all orders below n. Scaling
keeps the nth moment fixed while shrinking the absolute lower moments. -/
namespace Blocks
open Matrix

def node (n : ℕ) (i : Fin (n+1)) : ℝ := -((i.val:ℝ)+1)

lemma moment_vector (n : ℕ) (a : ℝ) :
    ∃ c : Fin (n+1) → ℝ, ∀ k ≤ n,
      ∑ i, c i * node n i ^ k = if k = n then a else 0 := by
  have hj : Function.Injective (node n) := by
    intro i j h
    simp only [node,neg_inj,add_left_inj,Nat.cast_inj] at h
    exact Fin.ext h
  have hs : Function.Surjective (vandermonde (node n)).transpose.mulVec := by
    rw [mulVec_surjective_iff_isUnit,isUnit_iff_isUnit_det,det_transpose,isUnit_iff_ne_zero]
    exact det_vandermonde_ne_zero_iff.mpr hj
  obtain ⟨c,hc⟩ := hs (fun i => if i.val = n then a else 0)
  refine ⟨c,fun k hk => ?_⟩
  simpa only [mulVec,dotProduct,transpose_apply,vandermonde_apply,mul_comm] using
    congrFun hc (⟨k,Nat.lt_succ_of_le hk⟩ : Fin (n+1))

structure Row (n : ℕ) where
  b : Fin (n+1) → ℝ
  c : Fin (n+1) → ℝ

def Row.term (r : Row n) (k) (i) := r.c i * r.b i ^ (k : ℕ)
def Row.moment (r : Row n) (k) := ∑ i, r.term k i
def Row.size (r : Row n) (k) := ∑ i, ‖r.term k i‖

def Row.Good (r : Row n) (a : ℝ) :=
  (∀ i, r.b i ≤ -((n:ℝ)+1)) ∧
    (∀ k < n, r.moment k = 0 ∧ r.size k ≤ (1/2:ℝ)^n) ∧ r.moment n = a

def scaled (c : Fin (n+1) → ℝ) (R : ℝ) : Row n :=
  ⟨fun i => R * node n i,fun i => c i / R^n⟩

lemma scaled_eq {R : ℝ} (hR : 0 < R) (c : Fin (n+1) → ℝ) {k : ℕ} (hk : k ≤ n) (i) :
    (scaled c R).term k i = (c i * node n i ^ k) / R^(n-k) := by
  rw [Row.term,scaled]
  simp only [mul_pow]
  rw [show R^n = R^(n-k) * R^k by rw [← pow_add,Nat.sub_add_cancel hk]]
  field_simp

lemma scaled_size {R : ℝ} (hR : 0 < R) (c : Fin (n+1) → ℝ) {k : ℕ} (hk : k ≤ n) :
    (scaled c R).size k = (∑ i, ‖c i * node n i ^ k‖) / R^(n-k) := by
  simp only [Row.size,scaled_eq hR c hk,norm_div,Real.norm_eq_abs,abs_of_pos (pow_pos hR _),
    Finset.sum_div]

lemma good_exists (n : ℕ) (a : ℝ) : ∃ r : Row n, r.Good a := by
  obtain ⟨c,hc⟩ := moment_vector n a
  let D := fun k : Fin n => (∑ i, ‖c i * node n i ^ k.val‖) / (1/2:ℝ)^n
  let R := max ((n:ℝ)+1) (∑ k, D k)
  have hR : (n:ℝ)+1 ≤ R := le_max_left ..
  have hp : 1 ≤ R := (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans hR
  have hr : 0 < R := zero_lt_one.trans_le hp
  have hm (k) (hk : k ≤ n) :
      (scaled c R).moment k = (if k = n then a else 0) / R^(n-k) := by
    rw [← hc k hk,Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => scaled_eq hr c hk i
  refine ⟨scaled c R,fun i => ?_,fun k hk => ⟨?_,?_⟩,by simp [hm n le_rfl]⟩
  · change R * -((i.val:ℝ)+1) ≤ _
    rw [mul_neg,neg_le_neg_iff]
    exact hR.trans (le_mul_of_one_le_right hr.le (le_add_of_nonneg_left (Nat.cast_nonneg _)))
  · simp [hm k hk.le,hk.ne]
  · have hD : D ⟨k,hk⟩ ≤ R := by
      refine (Finset.single_le_sum (f := D) (fun i _ => ?_) (Finset.mem_univ ⟨k,hk⟩)).trans
        (le_max_right ..)
      unfold D; positivity
    have hh := hD.trans (le_self_pow₀ hp (Nat.sub_ne_zero_of_lt hk))
    rw [scaled_size hr c hk.le,div_le_iff₀ (pow_pos hr _),mul_comm]
    exact (div_le_iff₀ (by positivity : 0 < (1/2:ℝ)^n)).mp hh

end Blocks

end Corner.Up

