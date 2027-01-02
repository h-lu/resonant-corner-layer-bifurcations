module
public import Resonant.Target.Average
public import Resonant.Control.Scalar

@[expose] public noncomputable section
namespace Corner.Target
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 400000
open Control Prescription
variable {F G M S : Controls → Line} {I J : Set ℝ} {r u : Controls}
  {C K D a b c x y t ε η ξ δ ν h L q : ℝ} {H : ℕ → ℝ} {z : Code}
  {N i n k j : ℕ} {p : Pulses N} {d : Data N} {Ξ : ℕ → Controls → ScalarChart N}
  {d₀ J₂ pwr γ T₀ : ℝ} {hh : Down p.H}

def interval (δ : ℝ) := Icc (-(3*δ)) (3*δ)

structure Local (M : Controls → Line) (a ν ε L ξ : ℝ) : Prop where
  scale : 0 < ν
  size : 0 < ε
  norm : 0 < L
  tol : 0 < ξ
  upper : ξ ≤ 1
  motion : Motion (interval (ε*ν)) M
  base : Bound (fun r => deriv (M r) 0 / ν) L
  curve : ∀ t ∈ interval (ε*ν), Bound (fun r => iteratedDeriv 2 (M r) t + 2*a^2) ξ

def speed (a L ε : ℝ) := 6*ε + L + 6*a^2*ε

namespace Local
variable (hM : Local M a ν ε L ξ)
include hM

lemma positive : 0 < ε*ν := mul_pos hM.size hM.scale

lemma zero : 0 ∈ interval (ε*ν) := abs_le.mp (by rw [abs_zero]; have := hM.positive; positivity)

lemma error (ht : t ∈ interval (ε*ν)) :
    Bound (fun r => skew M a r t) (6*ξ*(ε*ν)) := by
  refine (hM.motion.skew_bound (convex_Icc _ _) hM.zero hM.tol hM.curve ht).mono ?_
  rw [show 6*ξ*(ε*ν) = (2*ξ)*(3*(ε*ν)) by ring]
  exact mul_le_mul_of_nonneg_left (abs_le.mpr ht) (mul_nonneg two_pos.le hM.tol.le)

lemma velocity (ht : t ∈ interval (ε*ν)) :
    Bound (fun r => deriv (M r) t) (speed a L ε * ν) := by
  have h₀ := hM.base.left ν
  rw [abs_of_pos hM.scale] at h₀
  have h₁ : |2*a^2*t| ≤ 6*a^2*(ε*ν) := by
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*a^2)]
    exact (mul_le_mul_of_nonneg_left (abs_le.mpr ht) (by positivity :
      0 ≤ 2*a^2)).trans_eq (by ring)
  refine (((hM.error ht).add h₀).sub (Bound.constant h₁)).mono ?_ |>.eq ?_
  · unfold speed
    nlinarith only [mul_le_mul_of_nonneg_right hM.upper hM.positive.le]
  intro r
  rw [skew,mul_div_cancel₀ _ hM.scale.ne']
  ring

lemma value (ht : t ∈ interval (ε*ν)) :
    Bound (fun r => M r t - M r 0) (6*speed a L ε*ε*ν^2) := by
  have hp : 0 < speed a L ε := by have := hM.size; have := hM.norm; unfold speed; positivity
  have h := hM.motion.first_edge.bound (convex_Icc _ _)
    (fun _ _ hr hu _ hx => hM.motion.values.diff hr hu hx) hM.motion.first
    (mul_pos hp hM.scale) (fun _ hx => hM.velocity hx) ht hM.zero
  rw [sub_zero] at h
  exact h.mono ((mul_le_mul_of_nonneg_left (abs_le.mpr ht)
    (mul_nonneg two_pos.le (mul_pos hp hM.scale).le)).trans_eq (by ring))

lemma schedule (hc : |c| ≤ 1) (he : |η| ≤ 1) : Schedule (3*(ε*ν)) c η (ε*ν) :=
  ⟨hc,he,hM.positive,by linarith only [hM.positive]⟩

end Local


end Corner.Target
