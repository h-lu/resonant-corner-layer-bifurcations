module
public import Resonant.PhaseFiber.Affine

@[expose] public noncomputable section
namespace Corner.PhaseFiber
open Set Filter Topology MeasureTheory Metric
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 450000
open MovingJet RadialJet BlockSpeed
variable {k n m j l : ℕ} {x y u w : E k} {Φ Ψ : E k → ℝ} {F G Q : E k → E k}
    {a b c d s t r A B C H ε δ η ρ p : ℝ} {J K : E k →L[ℝ] E k} {tor : Bool}
open NearZero
variable {θ α : E m} {v y₀ : E n} {Y : E m → E n → E n}
    {P : E m → E n → E k} {γ : E m → E n} {L : E n →L[ℝ] E n}
    {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
open NormalGraph
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {f : E m × E n → ℝ} {U : E m × E n → E k} {W : E k → E k}
variable {R : ℝ} {M : E n →L[ℝ] E n}
variable {D : Family k m n}

structure Control (D : Family k m n) (G : E k → E k) (L : E n →L[ℝ] E n)
    (R a : ℝ) : Prop where
  pos : 0 < a
  radius : 0 < R
  length : ∀ θ, ‖D.center θ‖ ≤ R
  smooth : ContDiff ℝ ∞ G
  zero : ∀ θ, G (D.center θ) = 0
  lower : ∀ y, 2*a*‖y‖ ≤ ‖L y‖
  derivative : ∀ θ y, D.proj θ (fderiv ℝ G (D.center θ) (D.inc θ y)) = L y

namespace Control
variable (h : Control D G L R a)
include h

lemma uniform :
    ∀ᶠ d in 𝓝[>] (0:ℝ), d < 1 ∧ ∀ θ v, ‖v‖ ≤ d →
      ‖fderiv ℝ G (D.point θ v) - fderiv ℝ G (D.center θ)‖ ≤ a/2 := by
  have hc := h.smooth.continuous_fderiv (by simp)
  have hu := (isCompact_closedBall (0:E k) (R+1)).uniformContinuousOn_of_continuous hc.continuousOn
  obtain ⟨s,hs,he⟩ := Metric.uniformContinuousOn_iff.mp hu (a/2) (half_pos h.pos)
  filter_upwards [Azimuth.small.eventually (gt_mem_nhds hs),
    Azimuth.small.eventually (gt_mem_nhds zero_lt_one)] with d hd hd'
  refine ⟨hd',fun θ v hv => ?_⟩
  rw [← dist_eq_norm]
  apply le_of_lt
  apply he
  · rw [mem_closedBall,dist_zero_right]
    exact (D.bound θ v).trans (add_le_add (h.length _) (hv.trans hd'.le))
  · rw [mem_closedBall,dist_zero_right]
    linarith [h.length θ]
  · rw [D.dist]
    exact hv.trans_lt hd

lemma derivative_bound (hv : ‖D.point θ v‖ ≤ r)
    (hs : ‖fderiv ℝ G (D.point θ v) - fderiv ℝ G (D.center θ)‖ ≤ a/2)
    (he : ε*(1+‖D.point θ v‖^2) ≤ a/2)
    (hf : DilateField.Comparison F G r ε) :
    ‖fderiv ℝ (D.field F θ) v - L‖ ≤ a := by
  have hb : ‖fderiv ℝ F (D.point θ v) - fderiv ℝ G (D.center θ)‖ ≤ a := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ (fderiv ℝ G (D.point θ v)) _).trans ?_
    linarith [hf.derivative _ hv]
  refine ContinuousLinearMap.opNorm_le_bound _ h.pos.le fun y => ?_
  rw [_root_.sub_apply,D.df (hf.smooth _ hv),← h.derivative θ y,← map_sub,← _root_.sub_apply]
  exact (D.shrink _ _).trans (((fderiv ℝ F (D.point θ v) - fderiv ℝ G (D.center θ)).le_opNorm
    (D.inc θ y)).trans (by rw [D.iso]; exact mul_le_mul_of_nonneg_right hb (norm_nonneg _)))

end Control

end Corner.PhaseFiber
