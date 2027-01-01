module
public import Resonant.ArcTest.Triangle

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

lemma limit (hd : Continuous d) (hp : p ∈ Ioo 0 period) (hq : q ∈ Ioo 0 period)
    (hx : x ∈ Ioo 0 period) (hp₀ : d p = 0) (hq₀ : d q = 0) :
    Tendsto (fun ε => AngularCut.test (triangle ε p q x (d x)) d)
      (𝓝[>] (0:ℝ)) (𝓝 ((q-p)*‖d x‖^2)) := by
  have he := ((tip_limit hx.1 hx.2 hd (↑(q-p:ℝ)*d x)).sub
    (tip_limit hp.1 hp.2 hd (↑(q-x:ℝ)*d x))).sub
    (tip_limit hq.1 hq.2 hd (↑(x-p:ℝ)*d x))
  simp only [hp₀,hq₀,mul_zero,sub_zero] at he
  have hs : (star (↑(q-p:ℝ) * d x) * d x).re = (q-p)*‖d x‖^2 := by
    have hu : star (d x) * d x = ((‖d x‖^2:ℝ):ℂ) := by
      rw [Complex.ofReal_pow]
      exact (RCLike.inner_apply' (d x) (d x)).symm.trans (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) _)
    rw [star_mul,mul_right_comm,hu,mul_comm,Complex.star_def,Complex.conj_ofReal,← Complex.ofReal_mul,Complex.ofReal_re]
  rw [← hs]
  refine ((Complex.continuous_re.tendsto _).comp he).congr ?_
  intro ε
  change (_ - _ - _ : ℂ).re = (observe (triangle ε p q x (d x)) d).re
  rw [triangle,observe_sub hd,observe_sub hd] <;> first | exact smooth_tip .. | exact (smooth_tip ..).sub (smooth_tip ..)

lemma eventual_located (hp : p ∈ Ioo a b) (hq : q ∈ Ioo a b) (hx : x ∈ Ioo a b) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∃ l r, a < l ∧ r < b ∧ l < r ∧ Located l r ε p q x := by
  let l := min p (min q x)
  let y := max p (max q x)
  have hl : a < l := lt_min hp.1 (lt_min hq.1 hx.1)
  have hy : y < b := max_lt hp.2 (max_lt hq.2 hx.2)
  obtain ⟨r,h₁,h₂⟩ := exists_between hy
  have h₃ : l ≤ p := min_le_left ..
  have h₄ : p ≤ y := le_max_left ..
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr h₁)] with ε he
  have h₅ : y + ε ≤ r := by linarith [he.2]
  exact ⟨l,r,hl,h₂,lt_of_le_of_lt (h₃.trans h₄) h₁,h₃,
    (min_le_right ..).trans (min_le_left ..),(min_le_right ..).trans (min_le_right ..),
    le_trans (add_le_add_left h₄ _) h₅,
    le_trans (add_le_add_left ((le_max_left ..).trans (le_max_right ..)) _) h₅,
    le_trans (add_le_add_left ((le_max_right ..).trans (le_max_right ..)) _) h₅,he.1⟩

theorem interpolate (H : Law C d) (hC : 0 ≤ C) (ha : 0 < a) (hb : b < period)
    (hp : p ∈ Ioo a b) (hq : q ∈ Ioo a b) (hx : x ∈ Ioo a b)
    (hp₀ : d p = 0) (hq₀ : d q = 0) (hd : ∀ t ∈ Icc a b, ‖d t‖ ≤ L) :
    (q-p)*‖d x‖ ≤ C * (3*(b-a)^2) * L := by
  have he := Ioo_subset_Ioo ha.le hb.le
  have hl := limit H.1 (he hp) (he hq) (he hx) hp₀ hq₀
  have ht : (q-p)*‖d x‖^2 ≤ C * (3*(b-a)^2*‖d x‖) * L := by
    apply le_of_tendsto hl
    filter_upwards [eventual_located hp hq hx] with ε hε
    obtain ⟨l,r,hl,hr,hlr,h⟩ := hε
    exact (le_abs_self _).trans (local_test H ha hb hl hr hlr (triangle_smooth ..)
      (triangle_support h _) (fun t _ => triangle_bound h hl.le hr.le t _) hd)
  by_cases hz : d x = 0
  · have hL := (norm_nonneg _).trans (hd x (Ioo_subset_Icc_self hx))
    rw [hz,norm_zero,mul_zero]
    exact mul_nonneg (mul_nonneg hC (by positivity)) hL
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hz)
  linarith only [ht]

end Corner.ArcTest
