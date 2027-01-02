module
public import Resonant.ArcTest.Local

@[expose] public noncomputable section
namespace Corner.ArcTest
open Set Filter Topology Metric MeasureTheory TopologicalSpace 
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 450000
open Meridian (positive)
open AngularCut AngularLimit
variable {d g φ : ℝ → ℂ} {F G : Line}
  {a b c x y z t r s l m p q ε δ C L R T : ℝ} {u : ℂ}

open Real (smoothTransition)

def step (ε a x : ℝ) := smoothTransition ((x-a)/ε)
def hinge (ε a x : ℝ) := ∫ t in (0:ℝ)..(x-a), smoothTransition (t/ε)

lemma smooth_step (ε a : ℝ) : ContDiff ℝ ∞ (step ε a) :=
  Real.smoothTransition.contDiff.comp (by fun_prop : ContDiff ℝ ∞ (fun x : ℝ => (x-a)/ε))

lemma increasing (he : 0 < ε) (a : ℝ) : Monotone (step ε a) :=
  fun _ _ h => Real.smoothTransition.monotone
    (div_le_div_of_nonneg_right (by linarith) he.le)

lemma step_zero (he : 0 < ε) (h : x ≤ a) : step ε a x = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) he.le)

lemma step_one (he : 0 < ε) (h : a+ε ≤ x) : step ε a x = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div he).mpr (by linarith))

lemma step_out (he : 0 < ε) (h : x ∉ Icc a (a+ε)) : deriv (step ε a) x = 0 := by
  simp only [mem_Icc,not_and_or,not_le] at h
  rcases h with h|h
  · have ht : step ε a =ᶠ[𝓝 x] fun _ => 0 :=
      (eventually_lt_nhds h).mono fun _ hy => step_zero he hy.le
    rw [ht.deriv_eq,deriv_const']
  have ht : step ε a =ᶠ[𝓝 x] fun _ => 1 :=
    (eventually_gt_nhds h).mono fun _ hy => step_one he hy.le
  rw [ht.deriv_eq,deriv_const']

lemma continuous_slope (ε : ℝ) : Continuous (fun t : ℝ => smoothTransition (t/ε)) :=
  Real.smoothTransition.continuous.comp (by fun_prop : Continuous (fun t : ℝ => t/ε))

lemma slope (ε a x : ℝ) : HasDerivAt (hinge ε a) (step ε a x) x := by
  have hc := continuous_slope ε
  have he := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 (x-a))
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  have ht := he.comp x ((hasDerivAt_id' x).sub_const a)
  rw [mul_one] at ht
  exact ht

lemma smooth_hinge (ε a : ℝ) : ContDiff ℝ ∞ (hinge ε a) := by
  rw [contDiff_infty_iff_deriv,show deriv (hinge ε a) = step ε a from
    funext fun x => (slope ε a x).deriv]
  exact ⟨fun x => (slope ε a x).differentiableAt,smooth_step ..⟩

lemma before (he : 0 < ε) (h : x ≤ a) : hinge ε a x = 0 := by
  refine Eq.trans (b := ∫ _ in (0:ℝ)..(x-a), (0:ℝ)) ?_ (by simp)
  apply intervalIntegral.integral_congr
  rw [uIcc_of_ge (sub_nonpos.mpr h)]
  exact fun _ ht => Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ht.2 he.le)

lemma after (he : 0 < ε) (h : a+ε ≤ x) :
    hinge ε a x = hinge ε 0 ε + (x-a-ε) := by
  have hc := continuous_slope ε
  have ht : (∫ t in ε..(x-a), smoothTransition (t/ε)) = ∫ _ in ε..(x-a), (1:ℝ) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (show ε ≤ x-a by linarith)]
    exact fun _ ht => Real.smoothTransition.one_of_one_le ((one_le_div he).mpr ht.1)
  rw [hinge,hinge,sub_zero,← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 ε) (hc.intervalIntegrable ε (x-a)),ht,intervalIntegral.integral_const,
    smul_eq_mul,mul_one]

lemma hinge_bound (ε a x : ℝ) : |hinge ε a x| ≤ |x-a| := by
  rw [← Real.norm_eq_abs,hinge]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 1) fun t _ => ?_).trans_eq
    (by rw [one_mul,sub_zero])
  rw [Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
  exact Real.smoothTransition.le_one _

end Corner.ArcTest
