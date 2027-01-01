module
public import Resonant.NormalGap.Spectrum
public import Resonant.Dilation
public import Resonant.Pulse.Dual

@[expose] public noncomputable section
namespace Corner.NormalGap
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 470000
variable {V f g w φ : Line} {v : Normal} {r s t a b c h q M L R δ ε γ : ℝ}
  {n : ℕ} {j : LineJet}
lemma test_domain (hf : ContDiff ℝ 1 f) (hk : HasCompactSupport f) :
    LineDomain (lineJet f) := by
  have hc := hf.continuous
  have hd := hf.continuous_deriv (by decide)
  refine ⟨hc.memLp_of_hasCompactSupport hk,hd.memLp_of_hasCompactSupport hk.deriv,
    (continuous_id.abs.mul (hc.pow 2)).integrable_of_hasCompactSupport ?_,?_⟩
  · have hs : HasCompactSupport (fun t => f t ^ 2) := by
      simp only [sq]
      exact (show HasCompactSupport (f*f) from hk.mul_left)
    exact hs.mul_left
  intro w hw hw'
  have he := hw.continuous_deriv (by simp)
  change (∫ t, f t * deriv w t + deriv f t * w t) = 0
  have hi : Integrable (fun t => f t * deriv w t) :=
    (hc.mul he).integrable_of_hasCompactSupport hw'.deriv.mul_left
  have hj : Integrable (fun t => deriv f t * w t) :=
    (hd.mul hw.continuous).integrable_of_hasCompactSupport hw'.mul_left
  rw [integral_add hi hj,
    Pulse.parts hf (hw.of_le (by simp)) hw',neg_add_cancel]

open Corner.Dilation

lemma Inequality.transform (hl : Inequality V φ γ M) (hq : 0 < q)
    (hj : LineDomain j) :
    q^2 * (γ * (∫ t, (jet q j).val t ^ 2) - M * (∫ t, (jet q j).val t * scale q φ t)^2) ≤
      lineForm (potential q V) (jet q j) (jet q j) := by
  rw [form hq]
  simp only [jet,square hq,product hq]
  exact mul_le_mul_of_nonneg_left (hl _ hj) (sq_nonneg _)

lemma Inequality.scale (hl : Inequality V φ γ M) (hq : 0 < q)
    (hj : LineDomain j) :
    q^2 * (γ * (∫ t, j.val t ^ 2) - M * (∫ t, j.val t * Dilation.scale q φ t)^2) ≤
      lineForm (potential q V) j j := by
  simpa only [jet_cancel hq] using hl.transform hq (domain (inv_pos.mpr hq) hj)

lemma Inequality.physical (hl : Inequality V φ γ M) (hq : 0 < q) (hh : 0 < h)
    (hf : ContDiff ℝ 1 f) (hk : HasCompactSupport f) :
    q^2 * (γ * (∫ t, f t ^ 2) - M * (∫ t, f t * Dilation.scale (q/h) φ t)^2) ≤
      ∫ t, h^2 * deriv f t ^ 2 + 2*(q^2 * V (q*(t/h))) * f t ^ 2 := by
  have he := mul_le_mul_of_nonneg_left (hl.scale (div_pos hq hh) (test_domain hf hk))
    (sq_nonneg h)
  rw [← mul_assoc,← mul_pow,mul_div_cancel₀ _ hh.ne'] at he
  refine he.trans_eq ?_
  rw [lineForm,← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  dsimp only [lineJet,potential]
  rw [show q/h*t = q*(t/h) by ring]
  field_simp


end Corner.NormalGap
