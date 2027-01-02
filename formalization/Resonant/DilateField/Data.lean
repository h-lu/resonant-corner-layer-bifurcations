module
public import Resonant.DilateField.Change

@[expose] public noncomputable section
namespace Corner.DilateField
open Set Filter Topology MeasureTheory Metric
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 450000
open MovingJet RadialJet BlockSpeed
variable {k n m j l : ℕ} {x y u w : E k} {Φ Ψ : E k → ℝ} {F G Q : E k → E k}
    {a b c d s t r A B C H ε δ η ρ p : ℝ} {J K : E k →L[ℝ] E k} {tor : Bool}

structure Comparison (F G : E k → E k) (r ε : ℝ) : Prop where
  smooth : ∀ x, ‖x‖ ≤ r → ContDiffAt ℝ ∞ F x
  model : ContDiff ℝ ∞ G
  small : ‖F 0 - G 0‖ ≤ ε
  derivative : ∀ x, ‖x‖ ≤ r → ‖fderiv ℝ F x - fderiv ℝ G x‖ ≤ ε*(1+‖x‖^2)

lemma Comparison.nonneg (h : Comparison F G r ε) : 0 ≤ ε := (norm_nonneg _).trans h.small

lemma Comparison.value (h : Comparison F G r ε) (hx : ‖x‖ ≤ r) :
    ‖F x - G x‖ ≤ ε + ε*(1+‖x‖^2)*‖x‖ := by
  have hb : ∀ z ∈ closedBall (0:E k) ‖x‖,
      ‖fderiv ℝ (F-G) z‖ ≤ ε*(1+‖x‖^2) := by
    intro z hz
    rw [mem_closedBall,dist_zero_right] at hz
    have hs := hz.trans hx
    rw [fderiv_sub ((h.smooth z hs).differentiableAt (by simp)) (h.model.differentiable (by simp) z)]
    have := h.nonneg
    exact (h.derivative z hs).trans (by gcongr)
  have hd := (convex_closedBall (0:E k) ‖x‖).norm_image_sub_le_of_norm_fderiv_le
    (𝕜 := ℝ) (f := F-G) (fun z hz => ((h.smooth z (le_trans (by simpa using hz) hx)).sub
      h.model.contDiffAt).differentiableAt (by simp)) hb (mem_closedBall_self (norm_nonneg _))
    (show x ∈ closedBall 0 ‖x‖ by simp)
  rw [sub_zero] at hd
  rw [add_comm]
  exact (norm_le_norm_sub_add _ (F 0 - G 0)).trans (add_le_add hd h.small)

structure Data (Φ : E k → ℝ) (W F G : E k → E k) (r ε : ℝ) : Prop extends Comparison F G r ε where
  potential : Potential Φ W r
  factor : ∃ c > (0:ℝ), W = c • F

lemma rescale (hs : 0 < s) (h : Potential Φ F r) :
    Potential (pull s Φ) (actual s F) (r/s) := by
  refine ⟨fun x hx => ?_,fun x hx => ?_,fun x hx => ?_⟩
  · exact (h.smooth _ ((mem hs).mpr hx)).comp x (scalar k s).contDiff.contDiffAt
  · exact (contDiffAt_const (c := s)).smul ((h.field _ ((mem hs).mpr hx)).comp x
      (scalar k s).contDiff.contDiffAt)
  · rw [gradient_pull _ (h.smooth _ ((mem hs).mpr hx)),h.grad _ ((mem hs).mpr hx)]
    rfl

lemma scaled (hs : 0 < s) (h : Potential Φ F r)
    (hc : Comparison (stretch s F) G (r/s) ε) :
    Data (pull s Φ) (actual s F) (stretch s F) G (r/s) ε :=
  ⟨hc,rescale hs h,_,pow_pos hs 4,scaling hs F⟩

end Corner.DilateField
