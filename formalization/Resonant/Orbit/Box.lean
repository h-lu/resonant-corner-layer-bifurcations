module
public import Resonant.Orbit.Average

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

abbrev pane := Ioc (0:ℝ) 1
abbrev tile := pane ×ˢ pane
abbrev tileMeasure := ((volume : Measure ℝ).restrict pane).prod ((volume : Measure ℝ).restrict pane)

lemma tile_meas : MeasurableSet tile := measurableSet_Ioc.prod measurableSet_Ioc

lemma tile_restrict : meridianMeasure.restrict tile = tileMeasure := by
  have he : pane ⊆ Ico (0:ℝ) period := fun x hx =>
    ⟨hx.1.le,hx.2.trans_lt (by unfold period; linarith [Real.pi_gt_three])⟩
  rw [meridianMeasure,tile,← Measure.prod_restrict,Measure.restrict_restrict_of_subset he]

lemma tile_ae : ∀ᵐ p ∂tileMeasure, p ∈ tile := by
  rw [← tile_restrict]
  exact ae_restrict_mem tile_meas

lemma tile_int {E : Type} [NormedAddCommGroup E] {g : Plane → E} (h : Continuous g) :
    Integrable g tileMeasure := by
  rw [tileMeasure,Measure.prod_restrict]
  exact (h.continuousOn.integrableOn_compact
    (isCompact_Icc.prod isCompact_Icc)).mono_set (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

def mask (φ : Plane → ℂ) : Wave := Function.curry (tile.indicator (fun p => star (φ p)))

lemma mask_mem (hφ : Continuous φ) : WaveL2 (mask φ) := by
  change MemLp (tile.indicator (fun p => star (φ p))) 2 meridianMeasure
  rw [memLp_indicator_iff_restrict tile_meas.nullMeasurableSet,tile_restrict]
  exact (memLp_two_iff_integrable_sq_norm hφ.star.aestronglyMeasurable).mpr
    (tile_int (hφ.star.norm.pow 2))

def localTest (φ : Plane → ℂ) : Test := innerSL ℂ (rep (mask φ))

lemma localTest_apply (hφ : Continuous φ) (hf : Rep y f) :
    localTest φ y = ∫ p, φ p * f p.1 p.2 ∂tileMeasure := by
  change ⟪rep (mask φ),y⟫_ℂ = _
  rw [L2.inner_def,integral_congr_ae (prod_inner (read (mask_mem hφ)) hf),
    ← tile_restrict,← integral_indicator tile_meas]
  apply integral_congr_ae
  filter_upwards with p
  change star (tile.indicator (fun p => star (φ p)) p) * f p.1 p.2 = _
  by_cases hp : p ∈ tile <;> simp [hp]

def mean (φ : Plane → ℂ) (y : H) : Wave := Function.curry (average (localTest φ) y)

lemma mean_apply (hφ : Continuous φ) (hf : rapidWave f) (p : Plane) :
    mean φ (rep f) p.1 p.2 = ∫ q, φ q * f (q.1+p.1) (q.2+p.2) ∂tileMeasure := by
  change localTest φ (action (p,0) (rep f)) = _
  rw [localTest_apply hφ (action_rep hf _)]
  simp only [move_apply,zero_mul,phase_zero,one_mul]


end Corner.Orbit
