module
public import Resonant.Physical.Division

/-! Boundary cutoffs on a single patch. The transition is constant on
both tails. Its derivative along ∇u is uniformly bounded throughout the
shrinking strip. -/
@[expose] public noncomputable section
namespace Corner.Physical
open MeasureTheory Filter Set Topology Metric TopologicalSpace
open scoped ContDiff RealInnerProductSpace
set_option autoImplicit false
variable {N : ℕ} {d : Data N} {u f b : Field N} {x v : E N} {C B D : ℝ}

lemma transition_bound :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, |deriv Real.smoothTransition (t-1)| * |t| ≤ B := by
  have hc := (show ContDiff ℝ ∞ Real.smoothTransition from
    Real.smoothTransition.contDiff).continuous_deriv (by simp)
  have h : Continuous (fun t : ℝ => |deriv Real.smoothTransition (t-1)| * |t|) :=
    (hc.comp (continuous_id.sub continuous_const)).abs.mul continuous_id.abs
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (h.continuousOn (s := Icc 1 2))
  refine ⟨|B|,abs_nonneg _,fun t => ?_⟩
  by_cases ht : t ∈ Icc (1:ℝ) 2
  · exact (le_abs_self _).trans ((hB t ht).trans (le_abs_self B))
  have hz : deriv Real.smoothTransition (t-1) = 0 := by
    rcases lt_or_ge t 1 with h'|h'
    · have he : Real.smoothTransition =ᶠ[𝓝 (t-1)] (fun _ => 0) := by
        filter_upwards [gt_mem_nhds (sub_neg.mpr h')] with s hs
        exact Real.smoothTransition.zero_of_nonpos hs.le
      rw [he.deriv_eq,deriv_const]
    · have he : Real.smoothTransition =ᶠ[𝓝 (t-1)] (fun _ => 1) := by
        have ht' := lt_of_not_ge (fun h => ht ⟨h',h⟩)
        filter_upwards [lt_mem_nhds (show 1 < t-1 by linarith)] with s hs
        exact Real.smoothTransition.one_of_one_le hs.le
      rw [he.deriv_eq,deriv_const]
  rw [hz,abs_zero,zero_mul]
  exact abs_nonneg _

def step (f : Field N) (n : ℕ) (x : E N) := Real.smoothTransition (-(n:ℝ) * f x - 1)
def blend (b f : Field N) (n : ℕ) (x : E N) := 1 - b x * (1 - step f n x)

lemma step_diff (hf : ContDiffAt ℝ 1 f x) (n : ℕ) : ContDiffAt ℝ 1 (step f n) x :=
  (show ContDiff ℝ 1 Real.smoothTransition from Real.smoothTransition.contDiff).contDiffAt.comp x
    ((contDiffAt_const.mul hf).sub contDiffAt_const)

lemma step_zero (hf : ContinuousAt f x) (h : f x = 0) (n : ℕ) :
    step f n =ᶠ[𝓝 x] 0 := by
  have ht : ContinuousAt (fun y => -(n:ℝ) * f y) x := continuousAt_const.mul hf
  filter_upwards [ht.eventually (gt_mem_nhds (show -(n:ℝ)*f x < 1 by simp [h]))] with y hy
  exact Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr (le_of_lt hy))

lemma step_one (hf : ContinuousAt f x) (h : f x < 0) :
    ∀ᶠ n in atTop, step f n =ᶠ[𝓝 x] 1 := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ) * -f x) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const (neg_pos.mpr h)
  filter_upwards [ht.eventually (eventually_gt_atTop 2)] with n hn
  have hn' : 2 < -(n:ℝ) * f x := by simpa using hn
  have hc : ContinuousAt (fun y => -(n:ℝ) * f y) x := continuousAt_const.mul hf
  filter_upwards [hc.eventually (lt_mem_nhds hn')] with y hy
  exact Real.smoothTransition.one_of_one_le (by change 2 < -(n:ℝ) * f y at hy; linarith)

lemma step_bound (hf : ContDiffAt ℝ 1 f x)
    (hb : ∀ t : ℝ, |deriv Real.smoothTransition (t-1)| * |t| ≤ B)
    (hC : 0 ≤ C) (h : |fderiv ℝ f x v| ≤ C * |f x|) (n : ℕ) :
    |fderiv ℝ (step f n) x v| ≤ B * C := by
  have h' := (((hf.differentiableAt (by decide)).hasFDerivAt).const_mul (-(n:ℝ))).sub_const 1
  have hh := ((Real.smoothTransition.contDiff (n := ⊤)).differentiable
    (by simp) (-(n:ℝ)*f x - 1)).hasDerivAt.comp_hasFDerivAt x h'
  unfold step
  erw [hh.fderiv]
  simp only [smul_apply,smul_eq_mul,abs_mul]
  apply le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h (abs_nonneg _)) (abs_nonneg _))
  have ht := mul_le_mul_of_nonneg_right (hb (-(n:ℝ) * f x)) hC
  rw [abs_mul] at ht
  exact le_trans (le_of_eq (by ring)) ht

lemma blend_bound (hf : ContDiffAt ℝ 1 f x) (hb : ContDiffAt ℝ 1 b x)
    (h : b x ∈ Icc (0:ℝ) 1) (hk : |fderiv ℝ b x v| ≤ D) (n : ℕ)
    (hc : |fderiv ℝ (step f n) x v| ≤ C) :
    |fderiv ℝ (blend b f n) x v| ≤ D+C := by
  have hd := (((hb.differentiableAt (by decide)).hasFDerivAt).mul
    (((step_diff hf n).differentiableAt (by decide)).hasFDerivAt.const_sub 1)).const_sub 1
  unfold blend
  erw [hd.fderiv]
  simp only [neg_apply,add_apply,smul_apply,smul_eq_mul,abs_neg]
  have hs : 0 ≤ step f n x := Real.smoothTransition.nonneg _
  have ht : step f n x ≤ 1 := Real.smoothTransition.le_one _
  apply le_trans (abs_add_le _ _)
  simp only [abs_mul,abs_neg,abs_of_nonneg h.1,abs_of_nonneg (sub_nonneg.mpr ht)]
  nlinarith [h.2,abs_nonneg (fderiv ℝ b x v),abs_nonneg (fderiv ℝ (step f n) x v)]

end Corner.Physical
