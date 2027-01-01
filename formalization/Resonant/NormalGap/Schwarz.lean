module
public import Resonant.NormalGap.Physical

@[expose] public noncomputable section
namespace Corner.NormalGap
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 470000
variable {V f g w φ : Line} {v : Normal} {r s t a b c h q M L R δ ε γ : ℝ}
  {n : ℕ} {j : LineJet}
open Physical Outside Compression Velocity
variable {N : ℕ} {d : Data N} {D : Set (E N)} {x y : E N} {T : Collar d}
  {u ψ : Field N} {U : Family N} {χ η : Line} {B C A c₀ l : ℝ}
lemma schwarz {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ t, f t * g t ∂μ)^2 ≤ (∫ t, f t ^ 2 ∂μ) * (∫ t, g t ^ 2 ∂μ) := by
  have he {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
      ⟪hf.toLp f,hg.toLp g⟫ = ∫ t, f t * g t ∂μ := by
    rw [L2.inner_def]
    exact integral_congr_ae (by
      filter_upwards [hf.coeFn_toLp,hg.coeFn_toLp] with t ht ht'
      simp [ht,ht',mul_comm])
  have hl := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (hf.toLp f) (hg.toLp g)) 2
  rw [sq_abs,mul_pow,← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,he,he,he] at hl
  simpa only [sq] using hl

lemma schwarz_window (hf : ContinuousOn f (window d)) (hg : ContinuousOn g (window d)) :
    (∫ t in window d, f t * g t)^2 ≤
      (∫ t in window d, f t ^ 2) * (∫ t in window d, g t ^ 2) := by
  have hi (w : Line) (hw : ContinuousOn w (window d)) : MemLp w 2 (volume.restrict (window d)) :=
    (memLp_two_iff_integrable_sq (hw.aestronglyMeasurable measurableSet_Icc)).mpr
      ((hw.pow 2).integrableOn_compact isCompact_Icc)
  exact schwarz (hi _ hf) (hi _ hg)

lemma win_nonneg {f : Line} (hf : ∀ r ∈ window d, 0 ≤ f r) : 0 ≤ ∫ t in window d, f t :=
  setIntegral_nonneg measurableSet_Icc hf

lemma win_mono (hf : ContinuousOn f (window d)) (hg : ContinuousOn g (window d))
    (he : ∀ t ∈ window d, f t ≤ g t) :
    (∫ t in window d, f t) ≤ ∫ t in window d, g t :=
  setIntegral_mono_on (hf.integrableOn_compact isCompact_Icc) (hg.integrableOn_compact isCompact_Icc)
    measurableSet_Icc he

lemma win_int (hf : ContinuousOn f (window d)) : IntegrableOn f (window d) :=
  hf.integrableOn_compact isCompact_Icc


end Corner.NormalGap
