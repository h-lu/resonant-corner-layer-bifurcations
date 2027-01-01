module
public import Resonant.Flatten.Frame
public import Resonant.Physical.Switch
public import TauCeti.Analysis.Calculus.Gradient

/-! Testing a half-ball Sobolev derivative up to the flat face. The
normal test vanishes linearly, while tangential tests need no trace. -/
@[expose] public noncomputable section
namespace Corner.Flatten
open MeasureTheory Set Filter Topology Metric TopologicalSpace TauCeti Elliptic
open scoped RealInnerProductSpace ContDiff NNReal Distributions
set_option autoImplicit false
variable {N : ℕ} {e x y v : E N} {r : ℝ}
open Physical

variable {φ : Field N} {C : ℝ}

def χ (e : E N) := step (fun x => -height e x)

lemma χ_smooth (e : E N) (n : ℕ) : ContDiff ℝ 1 (χ e n) :=
  contDiff_iff_contDiffAt.mpr fun _ => step_diff (height e).contDiff.contDiffAt.neg n

lemma χ_germ (hx : 0 < height e x) : ∀ᶠ n in atTop, χ e n =ᶠ[𝓝 x] 1 :=
  step_one (height e).continuous.continuousAt.neg (neg_lt_zero.mpr hx)

lemma χ_support (e : E N) (n : ℕ) : tsupport (χ e n) ⊆ {x | 0 < height e x} := by
  intro x hx
  by_contra h
  have hh : 1 > -(n:ℝ) * -height e x :=
    lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg (by simp) (neg_nonneg.mpr (not_lt.mp h))) one_pos
  apply (notMem_tsupport_iff_eventuallyEq.mpr ?_) hx
  have hc : ContinuousAt (fun y => -(n:ℝ) * -height e y) x :=
    continuousAt_const.mul (height e).continuous.continuousAt.neg
  filter_upwards [hc.eventually (gt_mem_nhds hh)] with y hy
  exact Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr (le_of_lt hy))

def expr (u : W (upper e r)) (v : E N) (φ : Field N) (x : E N) :=
  fderiv ℝ φ x v * W1p.value u x + φ x * ⟪W1p.gradient u x,v⟫

lemma int_expr (u : W (upper e r)) (v : E N) (hφ : ContDiff ℝ 1 φ)
    (hc : HasCompactSupport φ) :
    Integrable (expr u v φ) (volume.restrict (upper e r : Set (E N))) := by
  have hm : MemLp (fun x => fderiv ℝ φ x v) 2 (volume.restrict (upper e r : Set (E N))) :=
    ((hφ.continuous_fderiv (by decide)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hc.fderiv_apply ℝ _)
  exact (hm.integrable_mul (Lp.memLp _)).add (W1p.integrable_mul_inner_gradient u hφ.continuous hc v)

lemma int_zero (u : W (upper e r)) (v : E N) (hφ : ContDiff ℝ 1 φ)
    (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ (upper e r : Set (E N))) :
    (∫ y in (upper e r : Set (E N)), expr u v φ y) = 0 := by
  obtain ⟨K,hK⟩ := hφ.lipschitzWith_of_hasCompactSupport hc (by decide)
  have hh := W1p.setIntegral_lineDeriv_mul_value_eq_neg (by norm_num) u hK hc hs v
  have hi := W1p.integrable_lineDeriv_mul_value u hK hc v
  have hj := W1p.integrable_mul_inner_gradient u hφ.continuous hc v
  have he (y) := (hφ.differentiable (by decide) y).lineDeriv_eq_fderiv (v := v)
  simp_rw [he] at hi hh
  rw [← add_eq_zero_iff_eq_neg,← integral_add hi hj] at hh
  exact hh

lemma expr_mul (u : W (upper e r)) (v : E N) (hφ : ContDiff ℝ 1 φ) (n) (x) :
    expr u v (χ e n * φ) x = χ e n x * expr u v φ x +
      fderiv ℝ (χ e n) x (φ x • v) * W1p.value u x := by
  have h := (((χ_smooth e n).differentiable (by decide) x).hasFDerivAt).mul
    ((hφ.differentiable (by decide) x).hasFDerivAt)
  simp [expr,h.fderiv]
  ring

lemma half_parts (u : W (upper e r)) (v : E N) (hφ : ContDiff ℝ 1 φ)
    (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ ball 0 r) (hC : 0 ≤ C)
    (hb : ∀ x, |φ x * height e v| ≤ C * |height e x|) :
    (∫ y in (upper e r : Set (E N)), expr u v φ y) = 0 := by
  obtain ⟨D,hD,hD'⟩ := transition_bound
  have hstep (n x) : |fderiv ℝ (χ e n) x (φ x • v)| ≤ D*C := by
    refine step_bound (height e).contDiff.contDiffAt.neg hD' hC ?_ n
    change |fderiv ℝ (-⇑(height e)) x (φ x • v)| ≤ _
    rw [((height e).hasFDerivAt.neg).fderiv]
    simpa only [neg_apply,map_smul,smul_eq_mul,mul_neg,abs_neg] using hb x
  have hi := int_expr u v hφ hc
  have hφn n := (χ_smooth e n).mul hφ
  have hcn n : HasCompactSupport (χ e n * φ) := hc.mul_left
  have hsn n : tsupport (χ e n * φ) ⊆ (upper e r : Set (E N)) :=
    fun _ hx => ⟨hs (tsupport_mul_subset_right hx),χ_support e n (tsupport_mul_subset_left hx)⟩
  have hf : IsFiniteMeasure (volume.restrict (upper e r : Set (E N))) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ]
    exact lt_of_le_of_lt (measure_mono inter_subset_left) measure_ball_lt_top
  have ht : Tendsto (fun n => ∫ x in (upper e r : Set (E N)), expr u v (χ e n * φ) x)
      atTop (𝓝 (∫ x in (upper e r : Set (E N)), expr u v φ x)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => |expr u v φ x| +
      D*C*|W1p.value u x|) (fun n => (int_expr u v (hφn n) (hcn n)).aestronglyMeasurable)
      (hi.abs.add (((Lp.memLp (W1p.value u)).integrable (by norm_num)).abs.const_mul _))
      (fun n => Eventually.of_forall fun x => ?_) ?_
    · rw [Real.norm_eq_abs,expr_mul u v hφ]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul,abs_of_nonneg (show 0 ≤ χ e n x from Real.smoothTransition.nonneg _)]
        exact mul_le_of_le_one_left (abs_nonneg _) (Real.smoothTransition.le_one _)
      · rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hstep n x) (abs_nonneg _)
    · filter_upwards [ae_restrict_mem (upper e r).isOpen.measurableSet] with x hx
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [χ_germ (e := e) (x := x) hx.2] with n hn
      simp [expr_mul u v hφ,hn.fderiv_eq,hn.eq_of_nhds]
  exact tendsto_nhds_unique ht (tendsto_const_nhds.congr'
    (Eventually.of_forall fun n => (int_zero u v (hφn n) (hcn n) (hsn n)).symm))

end Corner.Flatten
