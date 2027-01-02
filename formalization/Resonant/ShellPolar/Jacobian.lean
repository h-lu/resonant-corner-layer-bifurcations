module
public import Resonant.ShellPolar.Derivative

@[expose] public noncomputable section
namespace Corner.ShellPolar
open Set Filter Topology Metric MeasureTheory
open scoped Classical ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 300000
variable {N l k n : ℕ} {v : Normal} {d e : Data N} {x y z : E N} {p q : Field N}
  {U R V : Family N} {a b c h r s t L A I : ℝ} {χ : Line} {H : ℕ → ℝ}
open Shell
variable {g : E N ≃ₗᵢ[ℝ] E N} {u f : Field N} {B θ : ℝ} {M : ℕ}
open Physical Outside
variable {i j : Fin N} {F : E N →ₗ[ℝ] E N}

lemma det_diagonal (b : OrthonormalBasis (Fin N) ℝ (E N)) (m : Fin N → ℝ)
    (he : ∀ i, F (b i) = m i • b i) : LinearMap.det F = ∏ i, m i := by
  have hm : LinearMap.toMatrix b.toBasis b.toBasis F = Matrix.diagonal m := by
    ext i j
    rw [LinearMap.toMatrix_apply,OrthonormalBasis.coe_toBasis,he,map_smul,
      ← OrthonormalBasis.coe_toBasis,Module.Basis.repr_self]
    by_cases hij : i = j
    · subst j
      simp
    simp [hij]
  rw [← LinearMap.det_toMatrix b.toBasis F,hm,Matrix.det_diagonal]

lemma jacobian (hx : x ∈ sphere N) (t : ℝ) :
    jac (shell N) x t = (1+t)^(N-1) := by
  have hN : 0 < N := by
    by_contra! h
    have he : N = 0 := by omega
    subst N
    exact unit_ne hx (Subsingleton.elim _ _)
  let i : Fin N := ⟨0,hN⟩
  obtain ⟨b,hb⟩ := pivot x hx i
  let m : Fin N → ℝ := fun j => if j = i then 1 else 1+t
  suffices ∀ j, (LinearMap.id + t • (fderiv ℝ (shell N).normal x).toLinearMap : E N →ₗ[ℝ] E N)
      (b j) = m j • b j by
    rw [jac,det_diagonal b m this,← Finset.mul_prod_erase Finset.univ m (Finset.mem_univ i)]
    rw [show m i = 1 by simp [m],one_mul]
    calc
      _ = ∏ _j ∈ Finset.univ.erase i, (1+t) := Finset.prod_congr rfl fun j hj =>
        ite_eq_right (Finset.mem_erase.mp hj).1
      _ = _ := by simp
  intro j
  rw [LinearMap.add_apply,LinearMap.id_apply,LinearMap.smul_apply,
    ContinuousLinearMap.coe_coe,derivative_normal hx]
  by_cases h : j = i
  · subst j
    simp [m,hb,unit_iff.mp hx]
  have ht : inner ℝ x (b j) = 0 := by
    rw [← hb]
    exact b.orthonormal.2 (Ne.symm h)
  simp [m,h,ht,add_smul]

end Corner.ShellPolar
