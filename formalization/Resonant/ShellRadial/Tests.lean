module
public import Resonant.ShellRadial.Symmetry

@[expose] public noncomputable section
namespace Corner.ShellRadial
open Set Filter Topology Metric MeasureTheory
open scoped Classical ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 300000
variable {N l k n : ℕ} {v : Normal} {d e : Data N} {x y z : E N} {p q : Field N}
  {U R V : Family N} {a b c h r s t L A I : ℝ} {χ : Line} {H : ℕ → ℝ}
open Harmonic ShellPolar
variable {w : E N} {m i j : ℕ} {F G : Field N}

open Shell Physical
variable {f g u V₀ W₀ : Line} {ψ Y : Field N} {μ ν : ℝ}

lemma rad_int (N : ℕ) (hf : ContinuousOn f band) :
    IntegrableOn (fun r => r^(N-1)*f r) interiorR :=
  (((continuousOn_id.pow _).mul hf).integrableOn_compact (μ := volume) isCompact_Icc).mono_set
    inner_band

lemma rad_sub (N : ℕ) (hf : ContinuousOn f band) (hg : ContinuousOn g band) :
    radialInt N (f-g) = radialInt N f - radialInt N g := by
  simp only [unshift,Pi.sub_apply,mul_sub,integral_sub (rad_int N hf) (rad_int N hg)]

lemma rad_smul (N : ℕ) (a : ℝ) (f : Line) : radialInt N (a • f) = a * radialInt N f := by
  simp only [unshift,Pi.smul_apply,smul_eq_mul,mul_left_comm _ a,integral_const_mul]

lemma test_profile (hf : ContDiff ℝ ∞ f) (hs : tsupport f ⊆ interiorR) : Profile f := by
  have hz (r : ℝ) (hr : r ∉ interiorR) : deriv f r = 0 := by
    have he : f =ᶠ[𝓝 r] 0 := notMem_tsupport_iff_eventuallyEq.mp (fun h => hr (hs h))
    rw [he.deriv_eq]
    simp
  exact ⟨fun _ _ => hf.contDiffAt.of_le (by simp),hz _ (by simp [interiorR]),
    hz _ (by simp [interiorR])⟩

lemma test_zero (N : ℕ) (hf : ContinuousOn f band)
    (ht : ∀ g, Profile g → radialInt N (f*g) = 0) :
    ∀ r ∈ interiorR, f r = 0 := by
  let w := fun r => r^(N-1)*f r
  have hl : LocallyIntegrableOn w interiorR volume := (rad_int N hf).locallyIntegrableOn
  have hz : ∀ᵐ r ∂volume, r ∈ interiorR → w r = 0 := by
    apply isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero hl
    intro g hg _ hs
    have he := ht g (test_profile hg hs)
    rw [unshift] at he
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := interiorR) _]
    · refine Eq.trans (setIntegral_congr_fun measurableSet_Ioo ?_) he
      intro r _
      simp only [smul_eq_mul,w,Pi.mul_apply]
      ring
    · intro r hr
      rw [image_eq_zero_of_notMem_tsupport (fun h => hr (hs h)),zero_smul]
  have he : EqOn w 0 interiorR := by
    apply Measure.eqOn_open_of_ae_eq (μ := volume) _ isOpen_Ioo
      (((continuousOn_id.pow _).mul hf).mono inner_band) continuousOn_const
    filter_upwards [ae_restrict_mem measurableSet_Ioo,ae_restrict_of_ae hz] with r hr hh
    exact hh hr
  intro r hr
  exact (mul_eq_zero.mp (he hr)).resolve_left (pow_ne_zero _ (band_pos (inner_band hr)).ne')


end Corner.ShellRadial
