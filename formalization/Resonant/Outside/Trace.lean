module
public import Resonant.Outside.Pack

/-! Recover the tangential derivative bound from the exact Hilbert
tensor norm in (1.3). The projected vector is computed in the
ambient Euclidean space. -/
@[expose] public noncomputable section
namespace Corner.Outside
open Set Filter MeasureTheory Topology Metric TopologicalSpace TauCeti Physical
open scoped ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
variable {N : ℕ} {d : Data N} {hd : Geometry d} {h : ℝ} {u v : Field N}
variable {z w : Space hd} {F : Field N}
set_option maxHeartbeats 900000
open Nonlinear
variable {c C : ℝ} {U : Field N}
variable {x y : E N} {K R : ℝ}
variable {D B θ r : ℝ} {M : ℕ}
variable {f : Field N} {e a : E N} {k : ℕ}

def tangentGrad (d : Data N) (f : Field N) (y : E N) :=
  gradient f y - fderiv ℝ f y (d.normal y) • d.normal y

lemma tangent_apply (d : Data N) (f : Field N) (y e : E N) :
    ⟪tangentGrad d f y,e⟫ = fderiv ℝ f y (project d y e) := by
  rw [project,map_sub,map_smul,smul_eq_mul,tangentGrad,inner_sub_left,
    inner_gradient_left,real_inner_smul_left,mul_comm]

lemma cov_one (d : Data N) (f : Field N) (y : E N) :
    covNorm d f 1 y = ‖tangentGrad d f y‖ := by
  have h : ∀ I : Fin 1 → Fin N,
      cov d f 1 y (fun i => EuclideanSpace.single (I i) 1) =
        tangentGrad d f y (I 0) := by
    intro I
    simp only [cov]
    rw [← tangent_apply,EuclideanSpace.inner_single_right]
    simp
  rw [covNorm]
  refine Eq.trans ?_ (Real.sqrt_sq (norm_nonneg (tangentGrad d f y)))
  rw [EuclideanSpace.real_norm_sq_eq]
  refine congrArg Real.sqrt (Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin N)) _ _ ?_)
  intro I
  rw [h]
  rfl

lemma along_trace (hm : Member d B M θ h u) (hy : y ∈ d.surface) (hr : |r| < d.r₀)
    (he : fderiv ℝ d.q y e = 0) :
    |fderiv ℝ (traceError d u r) y e| ≤ B*h^(1-θ)*‖e‖ := by
  have hz : ⟪d.normal y,e⟫ = 0 := by
    rw [Data.normal,real_inner_smul_left,inner_gradient_left,he,mul_zero]
  have hp : project d y e = e := by rw [project,hz,zero_smul,sub_zero]
  have ho := hm.2.2.1.1
  have h₁ := hm.2.2.2.1 y hy r hr 1 (by omega)
  rw [cov_one,Nat.cast_one,mul_one] at h₁
  have hi := abs_real_inner_le_norm (tangentGrad d (traceError d u r) y) e
  rw [tangent_apply,hp] at hi
  exact hi.trans (mul_le_mul_of_nonneg_right h₁ (norm_nonneg _))

lemma unit_kernel (hn : 2 ≤ N) (T : E N →L[ℝ] ℝ) :
    ∃ e : E N, ‖e‖ = 1 ∧ T e = 0 := by
  have he : ∃ e : E N, T e = 0 ∧ e ≠ 0 := by
    by_contra! he
    have hi : Function.Injective T.toLinearMap :=
      LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr he)
    have h := LinearMap.finrank_le_finrank_of_injective hi
    simp only [E,finrank_euclideanSpace_fin,Module.finrank_self] at h
    omega
  obtain ⟨e,h,h'⟩ := he
  exact ⟨‖e‖⁻¹ • e,by rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr h')],by rw [map_smul,h,smul_zero]⟩

end Corner.Outside
