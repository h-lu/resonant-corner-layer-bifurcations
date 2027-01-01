module
public import Resonant.PhaseLift.Curve

@[expose] public noncomputable section
namespace Corner.NearZero
open Set Filter Topology MeasureTheory Metric
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 450000
open MovingJet RadialJet BlockSpeed
variable {k n m j l : ℕ} {x y u w : E k} {Φ Ψ : E k → ℝ} {F G Q : E k → E k}
    {a b c d s t r A B C H ε δ η ρ p : ℝ} {J K : E k →L[ℝ] E k} {tor : Bool}
open DilateField PhaseIndex
variable {W : E k → E k} {z : E k}

structure Stable (F : E k → E k) (J : E k →L[ℝ] E k) (r a : ℝ) : Prop where
  pos : 0 < a
  radius : 0 < r
  model : ∀ z, 2*a*‖z‖ ≤ ‖J z‖
  smooth : ∀ z, ‖z‖ ≤ r → ContDiffAt ℝ ∞ F z
  small : ‖F 0‖ < a*r/8
  bound : ∀ z, ‖z‖ ≤ r → ‖fderiv ℝ F z - J‖ ≤ a

namespace Stable
variable (h : Stable F J r a)
include h

lemma lower (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
    a*‖x-y‖ ≤ ‖F x-F y‖ := by
  have he := (convex_closedBall (0:E k) r).norm_image_sub_le_of_norm_fderiv_le'
    (f := F) (φ := J) (C := a) (fun z hz =>
      (h.smooth _ (by simpa using hz)).differentiableAt (by simp))
    (fun z hz => h.bound _ (by simpa using hz))
    (show y ∈ closedBall 0 r by simpa) (show x ∈ closedBall 0 r by simpa)
  have hh := norm_le_norm_sub_add (J (x-y)) (F x - F y)
  rw [norm_sub_rev] at hh
  linarith [h.model (x-y)]

lemma inj (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) (he : F x = F y) : x = y := by
  have hh := h.lower hx hy
  rw [he,sub_self,norm_zero] at hh
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right hh h.pos))

lemma bij (hx : ‖x‖ ≤ r) : Function.Bijective (fderiv ℝ F x) := by
  have hi : Function.Injective (fderiv ℝ F x) := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    have hb := ((fderiv ℝ F x - J).le_opNorm z).trans
      (mul_le_mul_of_nonneg_right (h.bound _ hx) (norm_nonneg _))
    rw [_root_.sub_apply,hz,zero_sub,norm_neg] at hb
    apply norm_le_zero_iff.mp
    apply nonpos_of_mul_nonpos_right _ h.pos
    linarith [h.model z]
  exact ⟨hi,(LinearMap.injective_iff_surjective (f := (fderiv ℝ F x).toLinearMap)).mp hi⟩

lemma inner (hx : ‖x‖ ≤ r) (he : ‖F x‖ ≤ ‖F 0‖) : ‖x‖ < r/4 := by
  have hh := h.lower hx (show ‖(0:E k)‖ ≤ r by simpa using h.radius.le)
  rw [sub_zero] at hh
  apply lt_of_mul_lt_mul_left _ h.pos.le
  linarith [norm_sub_le (F x) (F 0),h.small]

end Stable

end Corner.NearZero
