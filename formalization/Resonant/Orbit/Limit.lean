module
public import Resonant.Orbit.Local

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

def pair (μ : Measure Plane) (φ : Plane → ℂ) (L : Test) (y : H) :=
  ∫ p, φ p * average L y p ∂μ

lemma pair_limit {μ : Measure Plane} (hφ : Integrable φ μ) (L : Test) (y : H) :
    Tendsto (pair μ φ L) (𝓝[range readL] y) (𝓝 (pair μ φ L y)) := by
  let W (u : H) (p : Plane) := φ p * average L u p
  have hlim : Tendsto (fun u : H => u) (𝓝[range readL] y) (𝓝 y) := nhdsWithin_le_nhds
  refine tendsto_integral_filter_of_dominated_convergence (F := W) (f := W y)
    (fun p => ‖φ p‖ * (‖L‖ * (‖y‖+1))) ?_ ?_
    (hφ.norm.mul_const _) ?_
  · filter_upwards [self_mem_nhdsWithin] with u hu
    obtain ⟨f,rfl⟩ := hu
    have hx : Smooth (readL f) := (smooth_action f.property).contDiffAt
    exact hφ.aestronglyMeasurable.mul
      (L.continuous.comp (translate_smooth hx).continuous).aestronglyMeasurable
  · filter_upwards [hlim.norm.eventually (gt_mem_nhds
      (by linarith : ‖y‖ < ‖y‖+1))] with u hu
    filter_upwards with p
    unfold W average
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    refine (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    rw [translate_eq,LinearIsometry.norm_map]
    exact le_of_lt hu
  · filter_upwards with p
    exact tendsto_const_nhds.mul
      ((L.continuous.comp (translate p).continuous).continuousAt.tendsto.comp hlim)

def probe (f : Wave) (p : Plane) := star (f p.1 p.2)

lemma probe_int (hf : rapidWave f) : Integrable (probe f) meridianMeasure := by
  obtain ⟨C,_,hb⟩ := (fast hf).bound
  have hv : Integrable (fun p : Plane => (1+p.1^2)⁻¹) meridianMeasure := by
    simpa [meridianMeasure,circleMeasure] using
      integrable_inv_one_add_sq.mul_prod (integrable_const (μ := circleMeasure) (1:ℝ))
  refine (hv.const_mul C).mono' hf.1.continuous.star.aestronglyMeasurable ?_
  filter_upwards with p
  simpa only [probe,norm_star] using hb p.1 p.2

lemma probe_pair (hf : rapidWave f) (hg : Rep y g) :
    ⟪rep f,y⟫_ℂ = ∫ p, probe f p * g p.1 p.2 ∂meridianMeasure := by
  rw [L2.inner_def,integral_congr_ae (prod_inner (read (mem hf)) hg)]
  rfl

lemma shifted_pair (hf : rapidWave f) (hg : rapidWave g) (q : Plane) :
    ⟪rep f,translate q (rep g)⟫_ℂ =
    ∫ p, probe f p * Function.uncurry g (p+q) ∂meridianMeasure := by
  rw [translate_eq,probe_pair hf (action_rep hg _)]
  simp only [move_apply,zero_mul,phase_zero,one_mul,Function.uncurry,Prod.fst_add,Prod.snd_add]


end Corner.Orbit
