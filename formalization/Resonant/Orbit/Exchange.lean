module
public import Resonant.Orbit.Limit

@[expose] public noncomputable section
namespace Corner.Orbit
open Set Filter Topology MeasureTheory
open scoped ContDiff Classical ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 350000
variable {f g w u : Wave} {U V W : WaveJet} {M : Cylinder} {v : Normal}
  {a b c h z x t ε : ℝ} {s : ℂ} {i j k m n : ℕ} {p q : ℝ × ℝ}
open Meridian
variable {S : Scale} {y y₁ : H} {v₀ v₁ : graph S.A}
variable {r r₀ r₁ : Param}
open scoped BoundedContinuousFunction ENNReal
variable {F G : Plane → ℝ}

variable {φ ψ : Plane → ℂ}

def weave (φ : Plane → ℂ) (f g : Wave) (p q : Plane) : ℂ :=
  probe f p * (φ q * Function.uncurry g (p+q))

lemma weave_int (hφ : Continuous φ) (hf : rapidWave f) (hg : rapidWave g) :
    Integrable (Function.uncurry (weave φ f g)) (meridianMeasure.prod tileMeasure) := by
  have hc : Continuous (Function.uncurry (weave φ f g)) :=
    (hf.1.continuous.star.comp continuous_fst).mul ((hφ.comp continuous_snd).mul
      (hg.1.continuous.comp (continuous_fst.add continuous_snd)))
  obtain ⟨C,hC,hb⟩ := fast hg 0
  refine ((probe_int hf).norm.mul_prod ((tile_int hφ).norm.mul_const C)).mono'
    hc.aestronglyMeasurable ?_
  filter_upwards with p
  simp only [Function.uncurry,weave,norm_mul]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)) (norm_nonneg _)
  simpa only [pow_zero,one_mul] using hb (p.1+p.2).1 (p.1+p.2).2

lemma exchange_rapid (hφ : Continuous φ) (hf : rapidWave f) (hg : rapidWave g) :
    pair meridianMeasure (probe f) (localTest φ) (rep g) =
      pair tileMeasure φ (innerSL ℂ (rep f)) (rep g) := by
  have h := integral_integral_swap (f := weave φ f g) (weave_int hφ hf hg)
  refine Eq.trans ?_ (h.trans ?_)
  · apply integral_congr_ae
    filter_upwards with p
    change probe f p * mean φ (rep g) p.1 p.2 = _
    rw [mean_apply hφ hg p,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with q
    rw [weave,add_comm p q]
    rfl
  · apply integral_congr_ae
    filter_upwards with q
    change _ = φ q * ⟪rep f,translate q (rep g)⟫_ℂ
    rw [shifted_pair hf hg,← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun p => mul_left_comm _ _ _)

lemma exchange (hφ : Continuous φ) (hf : rapidWave f) (y : H) :
    pair meridianMeasure (probe f) (localTest φ) y = pair tileMeasure φ (innerSL ℂ (rep f)) y := by
  have : NeBot (𝓝[range readL] y) := mem_closure_iff_nhdsWithin_neBot.mp (dense y)
  refine tendsto_nhds_unique (pair_limit (probe_int hf) _ y) ((pair_limit (tile_int hφ) _ y).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with _ hu
  obtain ⟨g,rfl⟩ := hu
  exact (exchange_rapid hφ hf g.property).symm

theorem mean_pair (hφ : Continuous φ) (hf : rapidWave f) (hy : Smooth y) :
    ⟪rep f,rep (mean φ y)⟫_ℂ = ∫ p, φ p * ⟪rep f,translate p y⟫_ℂ ∂tileMeasure := by
  rw [probe_pair hf (read (mem (mean_rapid hφ hy)))]
  exact exchange hφ hf y


end Corner.Orbit
