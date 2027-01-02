module
public import Resonant.ArcTest.Hinge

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

def kernel (ε a : ℝ) := deriv (step ε a)

lemma kernel_cont (ε a : ℝ) : Continuous (kernel ε a) :=
  (smooth_step ε a).continuous_deriv (by simp)

lemma density (he : 0 < ε) (a x : ℝ) : 0 ≤ kernel ε a x := (increasing he a).deriv_nonneg

lemma unit (he : 0 < ε) (ha : 0 ≤ a) (hb : a+ε ≤ period) :
    (∫ x in (0:ℝ)..period, kernel ε a x) = 1 := by
  rw [kernel,intervalIntegral.integral_deriv_eq_sub
    (fun x _ => (smooth_step ε a).differentiable (by simp) x)
    ((kernel_cont ε a).intervalIntegrable _ _),step_one he hb,step_zero he ha,sub_zero]

def average (d : ℝ → ℂ) (ε a : ℝ) :=
  ∫ x in (0:ℝ)..period, (kernel ε a x : ℂ) * d x

lemma product_int (hd : Continuous d) (ε a : ℝ) :
    IntervalIntegrable (fun x => (kernel ε a x:ℂ) * d x) volume (0:ℝ) period :=
  ((Complex.continuous_ofReal.comp (kernel_cont ε a)).mul hd).intervalIntegrable _ _

lemma approximate (ha : 0 ≤ a) (hb : a < period) (hd : Continuous d) :
    Tendsto (fun ε => average d ε a) (𝓝[>] (0:ℝ)) (𝓝 (d a)) := by
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  obtain ⟨r,hr,hc⟩ := Metric.continuousAt_iff.mp (hd.continuousAt (x := a)) _ (half_pos hδ)
  filter_upwards [Ioo_mem_nhdsGT (lt_min hr (sub_pos.mpr hb))] with ε hε
  have he := hε.1
  obtain ⟨ht,hb'⟩ := lt_min_iff.mp hε.2
  have hu := unit he ha (show a+ε ≤ period by linarith)
  have hv : (∫ x in (0:ℝ)..period, (kernel ε a x:ℂ) * d a) = d a := by
    rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_of_le positive.le,
      integral_complex_ofReal,← intervalIntegral.integral_of_le positive.le,hu,
      Complex.ofReal_one,one_mul]
  have hq : average d ε a - d a = ∫ x in (0:ℝ)..period, (kernel ε a x:ℂ) * (d x - d a) := by
    simp only [mul_sub]
    rw [intervalIntegral.integral_sub (product_int hd _ _) (product_int (d := fun _ => d a)
      continuous_const _ _),hv]
    rfl
  rw [dist_eq_norm,hq]
  have hi := ((kernel_cont ε a).mul (continuous_const (y := δ/2))).intervalIntegrable (μ := volume) 0 period
  refine lt_of_le_of_lt (intervalIntegral.norm_integral_le_of_norm_le positive.le ?_ hi) ?_
  · filter_upwards with x _
    by_cases hx : x ∈ Icc a (a+ε)
    · have hl := hc (show dist x a < r by rw [Real.dist_eq,
        abs_of_nonneg (sub_nonneg.mpr hx.1)]; linarith [hx.2])
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (density he _ _)]
      rw [dist_eq_norm] at hl
      exact mul_le_mul_of_nonneg_left hl.le (density he _ _)
    simp [kernel,step_out he hx]
  change (∫ x in (0:ℝ)..period, kernel ε a x * (δ/2)) < δ
  simp only [intervalIntegral.integral_mul_const,hu,one_mul,half_lt_self hδ]

end Corner.ArcTest
