module
public import Resonant.ShellRadial.Equation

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

lemma rad_congr (N : ℕ) (he : EqOn f g interiorR) : radialInt N f = radialInt N g := by
  rw [unshift,unshift]
  exact setIntegral_congr_fun measurableSet_Ioo fun r hr => congrArg (r^(N-1)*·) (he hr)

lemma rad_square_pos (N : ℕ) (hf : ContinuousOn f band) (h₀ : ∃ r ∈ band, f r ≠ 0) :
    0 < radialInt N (f*f) := by
  have hs : 0 ≤ radialInt N (f*f) := by
    rw [unshift]
    exact setIntegral_nonneg measurableSet_Ioo (fun r hr =>
      mul_nonneg (pow_nonneg (band_pos (inner_band hr)).le _) (mul_self_nonneg _))
  rcases hs.eq_or_lt with hz|hz
  · exfalso
    rw [unshift] at hz
    let u := fun r => r^(N-1)*(f*f) r
    have hu : ContinuousOn u band := (continuousOn_id.pow _).mul (hf.mul hf)
    have h : u =ᵐ[volume.restrict interiorR] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae
        ((ae_restrict_mem measurableSet_Ioo).mono (fun r hr =>
          mul_nonneg (pow_nonneg (band_pos (inner_band hr)).le _) (mul_self_nonneg _)))
        (rad_int N (hf.mul hf))).mp hz.symm
    have he := Measure.eqOn_open_of_ae_eq h isOpen_Ioo (hu.mono inner_band) continuousOn_const
    have hc : EqOn u 0 band :=
      he.of_subset_closure hu continuousOn_const inner_band closure_I.symm.subset
    obtain ⟨r,hr,hne⟩ := h₀
    exact mul_ne_zero (pow_ne_zero _ (band_pos hr).ne') (mul_ne_zero hne hne) (hc hr)
  exact hz

lemma deriv_scale (c : ℝ) (f : Line) : deriv (c • f) = c • deriv f := by
  funext r
  exact deriv_const_mul_field (v := f) c

lemma Profile.smul (hf : Profile f) (c : ℝ) : Profile (c • f) := by
  refine ⟨fun r hr => contDiffAt_const.smul (hf.reg r hr),?_,?_⟩
  · rw [deriv_scale,Pi.smul_apply,hf.left,smul_zero]
  rw [deriv_scale,Pi.smul_apply,hf.right,smul_zero]

lemma op_smul (N : ℕ) (h L : ℝ) (V f : Line) (c : ℝ) :
    op N h L V (c • f) = c • op N h L V f := by
  funext r
  simp only [op,deriv_scale,Pi.smul_apply,smul_eq_mul]
  ring

lemma Channel.smul (hf : Channel N h L V₀ μ f) (c : ℝ) : Channel N h L V₀ μ (c • f) := by
  refine ⟨hf.toProfile.smul c,fun r hr => ?_⟩
  rw [op_smul,Pi.smul_apply,Pi.smul_apply,hf.eqn r hr]
  ring



lemma Channel.normalize (hf : Channel N h L V₀ μ f) (h₀ : ∃ r ∈ band, f r ≠ 0) :
    ∃ a : ℝ, 0 < a ∧ UnitState N h L V₀ μ (a • f) := by
  have hp := rad_square_pos N hf.cont h₀
  refine ⟨(Real.sqrt (radialInt N (f*f)))⁻¹,by positivity,hf.smul _,?_⟩
  rw [smul_mul_assoc,mul_smul_comm,rad_smul,rad_smul,← mul_assoc,← sq,inv_pow,Real.sq_sqrt hp.le,
    inv_mul_cancel₀ hp.ne']

lemma UnitState.nonzero (hf : UnitState N h L V₀ μ f) : ∃ r ∈ interiorR, f r ≠ 0 := by
  by_contra! he
  have hh : EqOn (f*f) 0 interiorR := by
    intro x hx
    simp [he x hx]
  have h := rad_congr N hh
  rw [hf.unit] at h
  simp [radialInt] at h


end Corner.ShellRadial
