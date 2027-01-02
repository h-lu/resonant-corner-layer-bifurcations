module
public import Resonant.BallZero.Step
public import Resonant.PairCubic.Third

@[expose] public noncomputable section
namespace Corner.BallZero
open Set Filter Topology Metric
open scoped Classical RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 400000
variable {k : ℕ} {x y : E k} {F G : E k → E k} {a b c t r ε : ℝ}
open scoped ContDiff
variable {Φ Ψ : E k → ℝ} {n m N l : ℕ} {s L K A J h d : ℝ}

structure Fourth (Φ : E k → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ Φ
  scale : ∀ (s : ℝ) x, Φ (s • x) = Φ x * s^4

namespace Fourth
variable (D : Fourth Φ)
include D

lemma along (x : E k) (n : ℕ) :
    iteratedDeriv n (fun t : ℝ => Φ (t • x)) 0 / n.factorial =
      if n = 4 then Φ x else 0 := by
  simp_rw [D.scale]
  rw [iteratedDeriv_const_mul_field,iteratedDeriv_fun_pow_zero]
  split_ifs with h
  · subst n
    field_simp
  · simp

lemma euler (x : E k) : ⟪gradient Φ x,x⟫ = 4*Φ x := by
  have h := (D.smooth.differentiable (by simp) ((1:ℝ) • x)).hasFDerivAt.comp_hasDerivAt (1:ℝ)
    ((hasDerivAt_id' (1:ℝ)).smul_const x)
  have H : HasDerivAt (fun t : ℝ => Φ (t • x)) (4*Φ x) 1 := by
    simp_rw [D.scale]
    convert ((hasDerivAt_pow 4 (1:ℝ)).const_mul (Φ x)) using 1
    simp [mul_comm]
  rw [inner_gradient_left]
  simpa using h.unique H

lemma regular : ContDiff ℝ ∞ (gradient Φ) := by
  let D₁ := (InnerProductSpace.toDual ℝ (E k)).symm
  exact D₁.contDiff.comp (D.smooth.fderiv_right (by simp))

lemma at_zero : gradient Φ 0 = 0 := by
  apply ext_inner_right ℝ
  intro x
  rw [inner_gradient_left,inner_zero_left]
  have h := (D.smooth.differentiable (by simp) ((0:ℝ) • x)).hasFDerivAt.comp_hasDerivAt (0:ℝ)
    ((hasDerivAt_id' (0:ℝ)).smul_const x)
  have H : HasDerivAt (fun t : ℝ => Φ (t • x)) 0 0 := by
    simp_rw [D.scale]
    simpa using (hasDerivAt_pow 4 (0:ℝ)).const_mul (Φ x)
  simpa using h.unique H

lemma cubic (s : ℝ) (x : E k) : gradient Φ (s • x) = s^3 • gradient Φ x := by
  by_cases hs : s = 0
  · simp [hs,D.at_zero]
  have ha := (D.smooth.differentiable (by simp) (s • x)).hasFDerivAt.comp x
    ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul s)
  have hb := (D.smooth.differentiable (by simp) x).hasFDerivAt.mul_const (s^4)
  have he : (Φ ∘ (fun y => s • y)) = fun y => Φ y * s^4 := funext (D.scale s)
  rw [he] at ha
  apply ext_inner_right ℝ
  intro y
  rw [real_inner_smul_left,inner_gradient_left,inner_gradient_left]
  have h := DFunLike.congr_fun (ha.unique hb) y
  simp at h
  apply mul_left_cancel₀ hs
  rw [h]
  ring

lemma third (x : E k) :
    iteratedFDeriv ℝ 3 (gradient Φ) x = iteratedFDeriv ℝ 3 (gradient Φ) 0 :=
  PairCubic.constant D.regular D.cubic x

end Fourth

end Corner.BallZero
