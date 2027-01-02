module
public import Resonant.Meridian.Ladder

@[expose] public noncomputable section
namespace Corner.Meridian
open Set Filter Topology MeasureTheory
open scoped ContDiff Classical ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 350000
variable {f g w u : Wave} {U V W : WaveJet} {M : Cylinder} {v : Normal}
  {a b c h z x t ε : ℝ} {s : ℂ} {i j k m n : ℕ} {p q : ℝ × ℝ}

variable {y y' w₀ : H}
variable {F G : Line} {d e : ℝ → ℂ} {l r : ℤ}


variable {μ : Measure ℝ}

lemma aux_inner (hd : MemLp d 2 μ) (he : MemLp e 2 μ) :
    ⟪hd.toLp d,he.toLp e⟫_ℂ = ∫ x, star (d x)*e x ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hd.coeFn_toLp,he.coeFn_toLp] with x ha hb
  rw [ha,hb,RCLike.inner_apply,mul_comm]
  rfl

lemma aux_norm (hd : MemLp d 2 μ) :
    ‖hd.toLp d‖^2 = ∫ x, ‖d x‖^2 ∂μ := by
  have he := aux_inner hd hd
  rw [inner_self_eq_norm_sq_to_K] at he
  have hn (x : ℝ) : star (d x)*d x = ((‖d x‖^2:ℝ):ℂ) := by
    rw [Complex.ofReal_pow]
    exact (RCLike.inner_apply' (d x) (d x)).symm.trans (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) _)
  simp_rw [hn] at he
  rw [integral_complex_ofReal] at he
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow]
  exact he

lemma harm_mem (l : ℤ) : MemLp (harm l) 2 circleMeasure := by
  apply (memLp_const (μ := circleMeasure) (p := 2) (1:ℝ)).mono'
    (harm_smooth l).continuous.aestronglyMeasurable
  exact Eventually.of_forall fun x => (harm_norm l x).le

lemma slices (hf : WaveL2 f) : ∀ᵐ z, MemLp (f z) 2 circleMeasure := by
  have hs := hf.aestronglyMeasurable
  have hi := hf.integrable_norm_pow (by decide)
  unfold meridianMeasure at *
  filter_upwards [hs.prodMk_left,hi.prod_right_ae] with z hm hint
  exact (memLp_two_iff_integrable_sq_norm hm).mpr hint

def coeff (f : Wave) (l : ℤ) (z : ℝ) : ℂ := ∫ x, star (harm l x) * f z x ∂circleMeasure

lemma coeff_bound (h : MemLp (f z) 2 circleMeasure) (l : ℤ) :
    ‖coeff f l z‖^2 ≤ ‖(harm_mem l).toLp _‖^2 * ∫ x, ‖f z x‖^2 ∂circleMeasure := by
  rw [coeff,← aux_inner (harm_mem l) h,← aux_norm h,← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) _

lemma coeff_mem (hf : WaveL2 f) (l : ℤ) : MemLp (coeff f l) 2 volume := by
  have ha := hf.aestronglyMeasurable
  have hi := hf.integrable_norm_pow (by decide)
  unfold meridianMeasure at *
  have hc : AEStronglyMeasurable (coeff f l) volume :=
    (((harm_smooth l).continuous.comp continuous_snd).star.aestronglyMeasurable.mul ha).integral_prod_right'
  apply (memLp_two_iff_integrable_sq_norm hc).mpr
  refine (hi.integral_prod_left.const_mul (‖(harm_mem l).toLp _‖^2)).mono'
    (hc.norm.pow 2) ?_
  filter_upwards [slices hf] with z hz
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact coeff_bound (f := f) hz l


end Corner.Meridian
