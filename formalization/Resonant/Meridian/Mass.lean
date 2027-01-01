module
public import Resonant.Meridian.Graph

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
variable {L : Ladder}
variable {S : Scale} {A : Weight}


def sqFn (f : Wave) (p : ℝ × ℝ) : ℝ := ‖f p.1 p.2‖^2
def mass (f : Wave) := ∫ p, sqFn f p ∂meridianMeasure

lemma sq_int (hf : WaveL2 f) : Integrable (sqFn f) meridianMeasure :=
  hf.integrable_norm_pow (by decide)

lemma Rep.mass_eq (hf : Rep y f) : mass f = ‖y‖^2 := by
  have he := hf.scalar hf
  rw [integral_pair hf.mem hf.mem,mul_div_cancel₀ _ period_ne,inner_self_eq_norm_sq_to_K] at he
  have hn (p : ℝ × ℝ) : Function.uncurry (prod f f) p = (sqFn f p:ℂ) := by
    rw [sqFn,Complex.ofReal_pow]
    exact (RCLike.inner_apply' (f p.1 p.2) (f p.1 p.2)).symm.trans (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) _)
  simp_rw [hn] at he
  rw [integral_complex_ofReal] at he
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow]
  exact he.symm

lemma mass_eq (hf : WaveL2 f) : mass f = period * waveNorm f ^ 2 :=
  (read hf).mass_eq.trans (read hf).norm_sq

lemma sq_weight (A : Weight) (f : Wave) (p : ℝ × ℝ) :
    sqFn (times A f) p = A p.1 ^ 2 * sqFn f p := by
  simp only [sqFn,times,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]

lemma sq_confine (f : Wave) (p : ℝ × ℝ) :
    sqFn (confine f) p = (1+|p.1|) * sqFn f p := by
  simp only [sqFn,confine,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,
    Real.sq_sqrt (show 0 ≤ 1+|p.1| by positivity)]

lemma sq_nonnegative (f : Wave) (p : ℝ × ℝ) : 0 ≤ sqFn f p := sq_nonneg _

lemma upper (S : Scale) : ∃ C ≥ (1:ℝ), ∀ f p,
    sqFn f p + sqFn (times S.A f) p ≤ C * sqFn (confine f) p := by
  obtain ⟨D,hD,hd⟩ := S.shift.upper
  refine ⟨1+D,by linarith,fun f p => ?_⟩
  rw [sq_weight,sq_confine,← mul_assoc,← one_add_mul]
  exact mul_le_mul_of_nonneg_right (by linarith [hd p.1,abs_nonneg p.1]) (sq_nonnegative _ _)

lemma lower (S : Scale) (f : Wave) (p : ℝ × ℝ) :
    sqFn (confine f) p ≤ sqFn f p + sqFn (times S.A f) p := by
  rw [sq_weight,sq_confine,← one_add_mul]
  exact mul_le_mul_of_nonneg_right (by linarith [S.shift.lower p.1]) (sq_nonnegative _ _)

lemma weight_mem (S : Scale) (hf : WaveL2 f) (hg : WaveL2 (confine f)) :
    WaveL2 (times S.A f) := by
  have hc : AEStronglyMeasurable (Function.uncurry (times S.A f)) meridianMeasure :=
    (Complex.continuous_ofReal.comp (S.A.continuous.comp continuous_fst)).aestronglyMeasurable.mul
      hf.aestronglyMeasurable
  obtain ⟨C,_,hh⟩ := upper S
  apply (memLp_two_iff_integrable_sq_norm hc).mpr
  refine ((sq_int hg).const_mul C).mono' (hc.norm.pow 2) ?_
  filter_upwards with p
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact (le_add_of_nonneg_left (sq_nonnegative _ _)).trans (hh f p)

lemma from_weight (S : Scale) (hf : WaveL2 f) (hg : WaveL2 (times S.A f)) :
    WaveL2 (confine f) := by
  have hc : AEStronglyMeasurable (Function.uncurry (confine f)) meridianMeasure :=
    (Complex.continuous_ofReal.comp
      (continuous_const.add continuous_fst.abs).sqrt).aestronglyMeasurable.mul hf.aestronglyMeasurable
  apply (memLp_two_iff_integrable_sq_norm hc).mpr
  refine ((sq_int hf).add (sq_int hg)).mono' (hc.norm.pow 2) ?_
  filter_upwards with p
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact lower S f p



lemma lower_mass (S : Scale) (hf : Rep y f) (hg : Rep y' (times S.A f)) :
    period * waveNorm (confine f)^2 ≤ ‖y‖^2 + ‖y'‖^2 := by
  have hm := from_weight S hf.mem hg.mem
  rw [← mass_eq hm,← hf.mass_eq,← hg.mass_eq,mass,mass,mass,
    ← integral_add (sq_int hf.mem) (sq_int hg.mem)]
  exact integral_mono (sq_int hm) ((sq_int hf.mem).add (sq_int hg.mem)) (lower S f)

lemma upper_mass (S : Scale) : ∃ C ≥ (1:ℝ), ∀ {f y y'}, Rep y f → Rep y' (times S.A f) →
    ‖y‖^2 + ‖y'‖^2 ≤ C*(period * waveNorm (confine f)^2) := by
  obtain ⟨C,hC,h⟩ := upper S
  refine ⟨C,hC,fun {f y y'} hf hg => ?_⟩
  have hm := from_weight S hf.mem hg.mem
  rw [← mass_eq hm,← hf.mass_eq,← hg.mass_eq,mass,mass,mass,
    ← integral_add (sq_int hf.mem) (sq_int hg.mem),← integral_const_mul]
  exact integral_mono ((sq_int hf.mem).add (sq_int hg.mem)) ((sq_int hm).const_mul _) (h f)


end Corner.Meridian
