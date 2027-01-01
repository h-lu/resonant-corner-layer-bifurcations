module
public import Resonant.NearZero.Stable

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

lemma vanishes (hf : DifferentiableAt ℝ F x) (hs : Function.Surjective (fderiv ℝ F x))
    (hm : IsLocalMin (fun y => ‖F y‖^2) x) : F x = 0 := by
  obtain ⟨z,hz⟩ := hs (F x)
  have he := DFunLike.congr_fun (hf.hasFDerivAt.norm_sq.fderiv.symm.trans hm.fderiv_eq_zero) z
  simp only [_root_.add_apply,ContinuousLinearMap.comp_apply,hz,innerSL_apply_apply,
    real_inner_self_eq_norm_sq,_root_.zero_apply,two_smul] at he
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))

lemma Stable.root (h : Stable F J r a) :
    ∃ x, ‖x‖ < r/4 ∧ F x = 0 ∧ ∀ y, ‖y‖ ≤ r → F y = 0 → y = x := by
  have hr := h.radius
  have h₀ := mem_closedBall_self (x := (0:E k)) hr.le
  have hc : ContinuousOn (fun z => ‖F z‖) (closedBall 0 r) :=
    fun z hz => (h.smooth z (by simpa using hz)).continuousAt.norm.continuousWithinAt
  obtain ⟨x,hx,hm⟩ := (isCompact_closedBall (0:E k) r).exists_isMinOn ⟨0,h₀⟩ hc
  have hx' : ‖x‖ ≤ r := by simpa using hx
  have hq := h.inner hx' (hm h₀)
  have ht : IsLocalMin (fun y => ‖F y‖^2) x := by
    filter_upwards [closedBall_mem_nhds_of_mem (show x ∈ ball (0:E k) r by
      rw [mem_ball,dist_zero_right]; linarith)] with y hy
    exact pow_le_pow_left₀ (norm_nonneg _) (hm hy) 2
  have hz := vanishes ((h.smooth _ hx').differentiableAt (by simp)) (h.bij hx').2 ht
  exact ⟨x,hq,hz,fun y hy he => h.inj hy hx' (he.trans hz.symm)⟩

lemma scalar_lower (hs : |s| = a) (z : E k) :
    2*(a/2)*‖z‖ ≤ ‖scalar k s z‖ := by
  rw [scalar_apply,norm_smul,Real.norm_eq_abs,hs]
  linarith

end Corner.NearZero
