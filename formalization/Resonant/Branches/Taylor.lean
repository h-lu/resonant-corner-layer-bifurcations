module
public import Corner.Scalar

@[expose] public noncomputable section
namespace Corner.Turning
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
open scoped ContDiff
variable {f g : Line} {r d e c a b l u x y t : ℝ}


lemma d2 (f : Line) : iteratedDeriv 2 f = deriv (deriv f) := by
  change iteratedDeriv (1+1) _ = _
  rw [iteratedDeriv_succ,iteratedDeriv_one]

lemma taylor_one (hx : x ≠ y) (hf : ContDiffAt ℝ ∞ f x) :
    taylorWithinEval f 1 (uIcc x y) x y = f x + (y-x)*deriv f x := by
  have hu := (hf.differentiableAt (by simp)).derivWithin
    (uniqueDiffOn_uIcc hx x left_mem_uIcc)
  rw [taylorWithinEval_succ]
  simp [iteratedDerivWithin_one,hu]

lemma taylor (hs : ∀ z : ℝ, |z| ≤ r → ContDiffAt ℝ ∞ f z)
    (hx : |x| ≤ r) (hy : |y| ≤ r) :
    ∃ z : ℝ, |z| ≤ r ∧
      f y - f x - (y-x)*deriv f x = iteratedDeriv 2 f z * (y-x)^2 / 2 := by
  by_cases h : x = y
  · exact ⟨x,hx,by simp [h]⟩
  have hsub : uIcc x y ⊆ Icc (-r) r := uIcc_subset_Icc (abs_le.mp hx) (abs_le.mp hy)
  have hreg : ContDiffOn ℝ ∞ f (uIcc x y) :=
    fun z hz => (hs _ (abs_le.mpr (hsub hz))).contDiffWithinAt
  obtain ⟨z,hz,he⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 1) h
    (hreg.of_le (by simp))
  refine ⟨z,abs_le.mpr (hsub ⟨hz.1.le,hz.2.le⟩),?_⟩
  rw [taylor_one h (hs _ hx),← sub_sub] at he
  norm_num [Nat.factorial] at he
  exact he

structure Arc (f : Line) (r d e : ℝ) : Prop where
  pos : 0 < r
  speed : 0 < d
  small : e ≤ d^2/4
  smooth : ∀ t : ℝ, |t| ≤ r → ContDiffAt ℝ ∞ f t
  curve : ∀ t : ℝ, |t| ≤ r → |iteratedDeriv 2 f t + d^2/2| ≤ e

namespace Arc
variable (h : Arc f r d e)
include h

lemma upper (hx : |x| ≤ r) : iteratedDeriv 2 f x ≤ -(d^2)/4 := by
  linarith only [h.small,(abs_le.mp (h.curve x hx)).2]

lemma negative (hx : |x| ≤ r) : iteratedDeriv 2 f x < 0 :=
  (h.upper hx).trans_lt (div_neg_of_neg_of_pos (neg_neg_of_pos (sq_pos_of_pos h.speed)) (by norm_num))

lemma drop (hx : |x| ≤ r) (hy : |y| ≤ r) :
    f y ≤ f x + (y-x) * deriv f x - d^2/8*(y-x)^2 := by
  obtain ⟨z,hz,he⟩ := taylor h.smooth hx hy
  linarith only [he,mul_le_mul_of_nonneg_right (h.upper hz) (sq_nonneg (y-x))]

end Arc
end Corner.Turning
