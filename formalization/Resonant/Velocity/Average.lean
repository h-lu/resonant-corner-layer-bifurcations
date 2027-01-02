module
public import Resonant.Velocity.Cutoff

@[expose] public noncomputable section
namespace Corner.Velocity
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 450000
open Physical Outside
variable {N : ℕ} {d : Data N} {x y z : E N} {r s t h a b : ℝ}
  {S D K : Set (E N)} {T : Collar d} {ψ f g u w : Field N} {χ η : Line} {v : Normal}
  {I : Set ℝ}
open Compression
variable {U : Family N} {W : Coeff N} {p q c C M A B L : ℝ} {F G : Line}
lemma supported (hc : Cut χ d.r₀) (hr : χ r ≠ 0) : r ∈ window d :=
  Ioo_subset_Icc_self (hc.2.2.2 (subset_tsupport χ hr))

lemma integrable_scaled (hv : Calibrated v) (hc : Cutoff χ d.r₀ a)
    (hf : ContinuousOn F (window d)) (p : ℝ) :
    Integrable (fun t => χ (p*t)^2 * F (p*t) * v.φ t ^ 2) := by
  obtain ⟨M,hM⟩ := (show IsCompact (window d) from isCompact_Icc).exists_bound_of_continuousOn hf
  have he : (fun t => χ (p*t)^2 * F (p*t) * v.φ t ^ 2) =
      fun t => χ (p*t)^2 * (window d).indicator F (p*t) * v.φ t ^ 2 := by
    funext t
    by_cases hz : χ (p*t) = 0
    · simp [hz]
    rw [indicator_of_mem (supported hc.cut hz)]
  have hm := (Tube.indicator_meas measurableSet_Icc hf).comp (show Measurable (fun t => p*t)
    from measurable_const.mul measurable_id)
  have hmeas : AEStronglyMeasurable (fun t => χ (p*t)^2 * F (p*t) * v.φ t ^ 2)
      volume := by
    rw [he]
    exact ((((hc.cut.2.1.continuous.comp (continuous_const.mul continuous_id)).pow 2).measurable.mul
      hm).mul (hv.smooth.continuous.pow 2).measurable).aestronglyMeasurable
  refine ((cutoff_int hv hc p).const_mul |M|).mono' hmeas (Eventually.of_forall fun t => ?_)
  by_cases hz : χ (p*t) = 0
  · simp [hz]
  rw [norm_mul,norm_mul,Real.norm_eq_abs,Real.norm_eq_abs (v.φ t ^ 2),abs_of_nonneg
    (sq_nonneg (χ (p*t))),abs_of_nonneg (sq_nonneg (v.φ t)),mul_left_comm |M|,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    ((hM _ (supported hc.cut hz)).trans (le_abs_self _)) (sq_nonneg _)) (sq_nonneg _)

lemma average_bound (hv : Calibrated v) (hd : Geometry d) (hy : y ∈ d.surface)
    (hc : Cutoff χ d.r₀ a) (hh : 0 < h) (hl : 1/2 ≤ amount v d χ h y)
    (hg : Major G) (he : ∀ t, width d h y*t ∈ window d → |F (width d h y*t)| ≤ G t) :
    |average v d χ h y F| ≤ 2 * Major.cost v G := by
  have hp := amount_pos hv hd hc.cut hh hy
  rw [average_eq hv hd hy hc.cut hh,abs_div,abs_of_pos hp,div_le_iff₀ hp]
  have hb (t : ℝ) : |χ (width d h y*t)^2 * F (width d h y*t)| ≤ 1 * G t := by
    by_cases hz : χ (width d h y*t) = 0
    · simpa [hz] using hg.pos t
    rw [abs_mul,abs_of_nonneg (sq_nonneg (χ _))]
    exact mul_le_mul (hc.sq _) (he t (supported hc.cut hz)) (abs_nonneg _) zero_le_one
  refine (hg.estimate hv hb).trans ?_
  linarith only [mul_le_mul_of_nonneg_left hl (hg.nonneg v)]



lemma centered_bound (hv : Calibrated v) (hd : Geometry d) (hy : y ∈ d.surface)
    (hc : Cutoff χ d.r₀ a) (hh : 0 < h) (hl : 1/2 ≤ amount v d χ h y)
    (hf : ContinuousOn F (window d)) (hg : Major G)
    (he : ∀ t, |χ (width d h y*t)^2 * F (width d h y*t) +
        Zoom.root d y ^ 2 * density v t| ≤ h * G t) :
    |average v d χ h y F| ≤ 2 * Major.cost v G * h := by
  have hp := amount_pos hv hd hc.cut hh hy
  rw [average_eq hv hd hy hc.cut hh,abs_div,abs_of_pos hp,div_le_iff₀ hp]
  have hb := hg.estimate hv he
  have hs := (density_int hv).const_mul (Zoom.root d y ^ 2)
  simp only [add_mul,mul_assoc (Zoom.root d y ^ 2),integral_add (integrable_scaled hv hc hf _) hs,
    integral_const_mul,cancellation hv,mul_zero,add_zero] at hb
  refine hb.trans ?_
  linarith only [mul_le_mul_of_nonneg_left hl (mul_nonneg (hg.nonneg v) hh.le)]

def envelope (B t : ℝ) := 1 + B*(B*|t|)

lemma envelope_major (hb : 0 < B) : Major (envelope B) :=
  (Major.const zero_le_one).add ((Major.const hb.le).mul ((Major.const hb.le).mul Major.coord))

lemma weight_average (hv : Calibrated v) (hd : Geometry d) (hy : y ∈ d.surface)
    (hc : Cutoff χ d.r₀ a) (hh : 0 < h) (hl : 1/2 ≤ amount v d χ h y) (hb : Scales d B) :
    |average v d χ h y (fun r => weight d h (d.atR y r) ^ 2)| ≤
      2 * Major.cost v (fun t => envelope B t ^ 2) := by
  apply average_bound hv hd hy hc hh hl ((envelope_major hb.pos).pow 2)
  intro t ht
  rw [abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (by unfold weight; positivity) (hb.weighted hd hy hh ht) _


end Corner.Velocity
