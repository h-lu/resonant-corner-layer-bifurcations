module
public import Resonant.Reduce.Analytic

@[expose] public noncomputable section
namespace Corner.Reduce
open Set Filter MeasureTheory Topology Metric TopologicalSpace TauCeti Physical Nonlinear Folds
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N k m : ℕ} {B : Base N} {x y : E N} {f g φ : Field N} {u v w z p q : X B}
    {h a b c μ : ℝ} {U : Family N}

variable {A : Resolution B h f} {I : Set ℝ} {ξ η : E k}



/- Negative coordinates in the actual Mathlib orthonormal eigenbasis. -/
namespace Negative
variable {J : E k →L[ℝ] E k} (hs : LinearMap.IsSymmetric J.toLinearMap)

lemma dim (k : ℕ) : Module.finrank ℝ (E k) = k := by simp [E]
def indices := {i : Fin k | hs.eigenvalues (dim k) i < 0}
abbrev Dom := ↥(indices hs) → ℝ

lemma rank : Module.finrank ℝ (Dom hs) = (indices hs).ncard := by
  rw [Module.finrank_pi,Set.fintypeCard_eq_ncard]

def axis := hs.eigenvectorBasis (dim k)

def read : E k →ₗ[ℝ] Dom hs :=
  LinearMap.pi fun i => (innerₗ (E k) (axis hs i))

def write : Dom hs →ₗ[ℝ] E k :=
  ∑ i : indices hs, (LinearMap.proj i : Dom hs →ₗ[ℝ] ℝ).smulRight (axis hs i)

lemma read_apply (ξ : E k) (i : indices hs) : read hs ξ i = ⟪axis hs i,ξ⟫ := rfl
lemma write_apply (u : Dom hs) : write hs u = ∑ i : indices hs, u i • axis hs i := by
  simp [write,LinearMap.sum_apply]

lemma eig (i : Fin k) : J (axis hs i) = (hs.eigenvalues (dim k) i) • axis hs i := by
  simpa only [RCLike.ofReal_real_eq_id,id_eq,axis] using! hs.apply_eigenvectorBasis (dim k) i

lemma nonnegative (ξ : E k) (hz : read hs ξ = 0) : 0 ≤ ⟪J ξ,ξ⟫ := by
  rw [← (axis hs).sum_inner_mul_inner]
  refine Finset.sum_nonneg fun i _ => ?_
  have he : ⟪J ξ,axis hs i⟫ = ⟪ξ,J (axis hs i)⟫ := hs _ _
  rw [he,eig,real_inner_smul_right,real_inner_comm ξ,mul_assoc]
  by_cases hi : i ∈ indices hs
  · have h0 : ⟪axis hs i,ξ⟫ = 0 := congrFun hz ⟨i,hi⟩
    rw [real_inner_comm, h0]
    simp
  exact mul_nonneg (le_of_not_gt hi) (mul_self_nonneg _)

lemma at_axis (u : Dom hs) (i : indices hs) : ⟪axis hs i,write hs u⟫ = u i := by
  rw [write_apply,inner_sum]
  refine (Finset.sum_eq_single i ?_ ?_).trans ?_
  · intro j _ h
    rw [real_inner_smul_right,(axis hs).orthonormal.2 (Subtype.val_injective.ne h.symm),mul_zero]
  · simp
  · rw [real_inner_smul_right,real_inner_self_eq_norm_sq,(axis hs).orthonormal.1,one_pow,mul_one]

lemma negative {u : Dom hs} (hu : u ≠ 0) : ⟪J (write hs u),write hs u⟫ < 0 := by
  have h : J (write hs u) = ∑ i : indices hs, u i • J (axis hs i) := by
    rw [write_apply,map_sum]
    simp only [map_smul]
  rw [h,sum_inner]
  simp_rw [real_inner_smul_left,eig,real_inner_smul_left,at_axis]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hu
  apply Finset.sum_neg' _ ⟨i,Finset.mem_univ _,?_⟩
  · intro j _
    have hh : hs.eigenvalues (dim k) j < 0 := j.2
    rw [mul_left_comm]
    exact mul_nonpos_of_nonpos_of_nonneg hh.le (mul_self_nonneg _)
  · rw [mul_left_comm]
    exact mul_neg_of_neg_of_pos i.2 (mul_self_pos.mpr hi)

end Negative


end Corner.Reduce

