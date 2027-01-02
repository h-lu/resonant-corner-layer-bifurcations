module
public import Resonant.LogBounds.Layer

@[expose] public noncomputable section
namespace Corner.LogBounds
open Set Filter Topology Metric
open scoped Classical NNReal ENNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
open scoped ContDiff RealInnerProductSpace
open RefBuild NormalODE Outside Physical
variable {N : ℕ} {d : Data N} {x y z n : E N} {K O D : Set (E N)}
    {v : Normal} {U : Family N} {Y : E N → Line}
    {χ : Line} {h r s b : ℝ}


lemma constant (i : ℕ) (h c : ℝ) : |logD i (fun _ => c) h| ≤ |c| := by
  cases i <;> simp [logD,iteratedDeriv_const]

lemma term_eq (v : Normal) (d : Data N) (D : Set (E N)) (χ : Line) (y : E N)
    (r : ℝ) (hh : 0 < h) :
    (fun t => innerTerm v d D χ t y r) =ᶠ[𝓝 h]
      (fun t => layer (W₀ v d D y) r (χ r) t - χ r * d.κ y * |r|) := by
  filter_upwards [Ioi_mem_nhds hh] with t ht
  have h0 : 0 < t := ht
  rw [innerTerm,layer,abs_div,abs_of_pos h0,mul_sub]
  congr 1
  field_simp

lemma term_bound (hd : Geometry d) (hv : Calibrated v) (hl : Label d D)
    (hc : Cut χ d.r₀) (i : ℕ) :
    ∃ C > 0, ∀ y ∈ d.surface, ∀ r : ℝ, |r| < d.r₀ → ∀ h ∈ Ioc (0:ℝ) 1,
      ContDiffAt ℝ ∞ (fun t => innerTerm v d D χ t y r) h ∧
      |logD i (fun t => innerTerm v d D χ t y r) h| ≤ C := by
  obtain ⟨T⟩ := collar hd
  obtain ⟨W,hw⟩ := tube_exists hd hv hl T
  have hk : d.surface ⊆ region T := fun _ hy => (T.near hd hy).self_of_nhds
  have hb : Both (region T) 1 (W 0) := Inner.bound hw 0
  obtain ⟨C,hC,ht⟩ := layer_bound (region_open T) hk hd.surface_compact hb i
  obtain ⟨A,hA⟩ := (isCompact_Icc (a := -d.r₀) (b := d.r₀)).exists_bound_of_continuousOn
    hc.2.1.continuous.continuousOn
  obtain ⟨B,hB⟩ := hd.surface_compact.exists_bound_of_continuousOn
    (show ContinuousOn (ratio T) d.surface from
      fun _ hy => ((ratio_smooth hd T) _ (hk hy)).continuousAt.continuousWithinAt)
  have h0 := hc.1
  refine ⟨|A| * C*(1+d.r₀) + |A| * |B| * d.r₀ + 1,by positivity,fun y hy r hr h hh => ?_⟩
  have he := term_eq v d D χ y r hh.1
  rw [← hw.at_surface hd hl hy] at he
  have hf := layer_reg (hb.reg.slice (hk hy)) hh.1 r (χ r)
  refine ⟨(hf.sub contDiffAt_const).congr_of_eventuallyEq he,?_⟩
  have ha : |χ r| ≤ |A| := (hA r (abs_le.mp hr.le)).trans (le_abs_self _)
  have hb' : |d.κ y| ≤ |B| := by
    rw [← ratio_at hd T hy]
    exact (hB y hy).trans (le_abs_self _)
  rw [log_congr he,log_sub hf contDiffAt_const]
  refine (abs_sub ..).trans (le_trans (add_le_add ?_ ?_) (le_add_of_nonneg_right zero_le_one))
  · exact (ht y hy r (χ r) h hh.1).trans (mul_le_mul
      (mul_le_mul_of_nonneg_right ha hC.le) (add_le_add hh.2 hr.le)
      (add_nonneg hh.1.le (abs_nonneg _)) (by positivity))
  · refine (constant ..).trans ?_
    rw [abs_mul,abs_mul,abs_abs]
    exact mul_le_mul (mul_le_mul ha hb' (abs_nonneg _) (abs_nonneg _)) hr.le
      (abs_nonneg _) (by positivity)
end Corner.LogBounds
