module
public import Resonant.Meridian.Bracket

@[expose] public noncomputable section
namespace Corner.Meridian
open Set Filter Topology MeasureTheory
open scoped ContDiff Classical ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 350000
variable {f g w u : Wave} {U V W : WaveJet} {M : Cylinder} {v : Normal}
  {a b c h z x t ε : ℝ} {s : ℂ} {i j k m n : ℕ} {p q : ℝ × ℝ}

variable {y y' w₀ : H}


def Fast (f : Wave) : Prop :=
  ∀ j : ℕ, ∃ C > 0, ∀ z x : ℝ, (1+|z|)^j * ‖f z x‖ ≤ C

lemma fast (hf : rapidWave f) : Fast f := by
  intro j
  obtain ⟨C,hC,hb⟩ := hf.2.2 0 j
  refine ⟨C,hC,fun z x => ?_⟩
  simpa only [norm_iteratedFDeriv_zero,Function.uncurry_apply_pair] using hb z x

lemma Fast.bound (hf : Fast f) : ∃ C > 0, ∀ z x, ‖f z x‖ ≤ C * (1+z^2)⁻¹ := by
  obtain ⟨C,hC,hb⟩ := hf 2
  refine ⟨C,hC,fun z x => ?_⟩
  rw [← div_eq_mul_inv,le_div_iff₀ (by positivity),mul_comm]
  exact (mul_le_mul_of_nonneg_right (by nlinarith [_root_.sq_abs z,abs_nonneg z]
    : 1+z^2 ≤ (1+|z|)^2) (norm_nonneg _)).trans (hb z x)

lemma Fast.mem (hf : Fast f) (hc : Continuous (Function.uncurry f)) : WaveL2 f := by
  obtain ⟨C,hC,hb⟩ := hf.bound
  have hi := integrable_inv_one_add_sq
  have hv : Integrable (fun p : ℝ × ℝ => (1+p.1^2)⁻¹) meridianMeasure := by
    simpa [meridianMeasure,circleMeasure] using hi.mul_prod (integrable_const (μ := circleMeasure) (1:ℝ))
  refine (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr ?_
  refine (hv.const_mul (C^2)).mono' (hc.norm.pow 2).aestronglyMeasurable ?_
  filter_upwards with p
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  refine (pow_le_pow_left₀ (norm_nonneg _) (hb p.1 p.2) 2).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_of_le_one (by positivity)
    (inv_le_one_of_one_le₀ (by nlinarith)) (by decide)) (sq_nonneg _)

lemma mem (hf : rapidWave f) : WaveL2 f := (fast hf).mem hf.1.continuous



lemma Fast.poly (hf : Fast f) (i : ℕ) (hC : 0 < c)
    (he : ∀ z x, ‖g z x‖ ≤ c * (1+|z|)^i * ‖f z x‖) : Fast g := by
  intro j
  obtain ⟨C,hp,hb⟩ := hf (j+i)
  refine ⟨c*C,by positivity,fun z x => ?_⟩
  have hh := mul_le_mul_of_nonneg_left (hb z x) hC.le
  rw [pow_add] at hh
  exact (mul_le_mul_of_nonneg_left (he z x) (by positivity : 0 ≤ (1+|z|)^j)).trans
    (by linarith only [hh])

lemma confine_mem (hf : rapidWave f) : WaveL2 (confine f) := by
  have ha : Fast (confine f) := by
    refine (fast hf).poly 1 one_pos ?_
    intro z x
    rw [confine,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),
      one_mul,pow_one]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr
      ⟨by positivity,by nlinarith [abs_nonneg z]⟩) (norm_nonneg _)
  refine ha.mem ?_
  exact (Complex.continuous_ofReal.comp
    (continuous_const.add continuous_fst.abs).sqrt).mul hf.1.continuous


end Corner.Meridian
