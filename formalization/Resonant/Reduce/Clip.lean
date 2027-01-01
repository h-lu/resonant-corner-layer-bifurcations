module
public import Resonant.Reduce.Compact
public import Resonant.Outside.Interval

@[expose] public noncomputable section
namespace Corner.Reduce
open Set Filter MeasureTheory Topology Metric TopologicalSpace TauCeti Physical Nonlinear Folds
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N k m : ℕ} {B : Base N} {x y : E N} {f g φ : Field N} {u v w z p q : X B}
    {h a b c μ : ℝ} {U : Family N}



open Outside

lemma clip_eq (hb : 0 < b) (x : ℝ) :
    clippedSquare b x = 2*clip (-b) b x*x - (clip (-b) b x)^2 := by
  unfold clippedSquare clip
  split
  · rename_i h
    rw [max_eq_left (abs_le.mp h).1,min_eq_left (abs_le.mp h).2]
    ring
  · rename_i h
    rcases lt_abs.mp (lt_of_not_ge h) with ht|ht
    · rw [max_eq_left (by linarith),min_eq_right ht.le,abs_of_pos (hb.trans ht)]
    · rw [max_eq_right (by linarith),min_eq_left (by linarith),abs_of_neg (by linarith)]
      ring

lemma support_line (hb : 0 < b) {t : ℝ} (ht : t ∈ Icc (-b) b) (x : ℝ) :
    2*t*x-t^2 ≤ clippedSquare b x := by
  unfold clippedSquare
  split
  · nlinarith [sq_nonneg (x-t)]
  · rename_i h
    rcases lt_abs.mp (lt_of_not_ge h) with hi|hi
    · rw [abs_of_pos (hb.trans hi)]
      nlinarith [ht.2]
    · rw [abs_of_neg (by linarith)]
      nlinarith [ht.1]

lemma clip_support (hb : 0 < b) (x y : ℝ) :
    (2*clip (-b) b x)*(y-x) ≤ clippedSquare b y - clippedSquare b x := by
  rw [clip_eq hb x]
  linarith [support_line hb (clip_bound (show -b ≤ b by linarith) x) y]

lemma clip_derivative (hb : 0 < b) (x : ℝ) :
    HasDerivAt (clippedSquare b) (2*clip (-b) b x) x := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have ht : Tendsto (fun t => 2*clip (-b) b (x+t)) (𝓝[≠] (0:ℝ)) (𝓝 (2*clip (-b) b x)) := by
    have hc : Continuous (fun t => 2*clip (-b) b (x+t)) := by unfold clip; fun_prop
    simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {(0:ℝ)}ᶜ))
  have h0 := tendsto_const_nhds (x := 2*clip (-b) b x) (f := 𝓝[≠] (0:ℝ))
  have hl := h0.min ht
  have hu := h0.max ht
  rw [min_self] at hl
  rw [max_self] at hu
  have h (t : ℝ) (ht : t ≠ 0) :
      t⁻¹ • (clippedSquare b (x+t) - clippedSquare b x) ∈
        Icc (min (2*clip (-b) b x) (2*clip (-b) b (x+t)))
          (max (2*clip (-b) b x) (2*clip (-b) b (x+t))) := by
    have h₁ := clip_support hb x (x+t)
    have h₂ := clip_support hb (x+t) x
    rw [smul_eq_mul,inv_mul_eq_div]
    rcases lt_or_gt_of_ne ht with h'|h'
    · exact ⟨min_le_of_right_le ((le_div_iff_of_neg h').mpr (by linarith)),
        le_max_of_le_left ((div_le_iff_of_neg h').mpr (by linarith))⟩
    · exact ⟨min_le_of_left_le ((le_div_iff₀ h').mpr (by linarith)),
        le_max_of_le_right ((div_le_iff₀ h').mpr (by linarith))⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
    (eventually_mem_nhdsWithin.mono fun t ht => (h t ht).1)
    (eventually_mem_nhdsWithin.mono fun t ht => (h t ht).2)

lemma clip_c1 (hb : 0 < b) : ContDiff ℝ 1 (clippedSquare b) := by
  refine contDiff_one_iff_deriv.mpr ⟨fun x => (clip_derivative hb x).differentiableAt,?_⟩
  rw [show deriv (clippedSquare b) = fun x => 2*clip (-b) b x from funext fun _ =>
    (clip_derivative hb _).deriv]
  unfold clip
  fun_prop

lemma clip_lipschitz (hb : 0 < b) (x y : ℝ) :
    |clippedSquare b x-clippedSquare b y| ≤ 2*b*|x-y| := by
  simp only [← Real.norm_eq_abs]
  apply (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun x _ => (clip_derivative hb x).differentiableAt) _ trivial trivial
  intro z _
  rw [(clip_derivative hb z).deriv,Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact mul_le_mul_of_nonneg_left (abs_le.mpr (clip_bound (by linarith) _)) (by norm_num)


end Corner.Reduce

