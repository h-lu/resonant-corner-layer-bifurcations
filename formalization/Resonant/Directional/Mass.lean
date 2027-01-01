module
public import Resonant.Directional.Resolvent

@[expose] public noncomputable section
namespace Corner.Directional
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
open scoped ContDiff
open Physical Nonlinear Folds Reduce Crossing Away Isolate RankOne
variable {ι : Type} {R : Regime ι} {n k : ℕ}
  {N : ℕ} {B : Base N} {U : Family N} {χ : RealChart N} {f : ι → RealPath N}
  {H t h K T β p L A₀ δ : ℝ}


namespace Paths
variable (s : Paths B R L A₀ T p f)
include s

lemma moment (n : ℕ) : Tame R p n (fun i a => massD B ((f i).graph a)) := by
  have hv := s.vector n
  exact hv.bilin (hv.mul hv) (pair B)

lemma lower : ∀ᶠ z in (during R p).l, R.h z.1 ^ A₀ / 2 ≤ massD B ((f z.1).graph 0) z.2 := by
  apply over_iff.mpr
  filter_upwards [s.rect,s.slices] with i hi hj t ht
  have he := hj.self_of_nhds _ ht
  rw [he.mass_eq]
  exact (hi.self_of_nhds.2.2.2 _ ht).2.2.2.2.1

lemma mass_pos : ∀ᶠ z in (during R p).l, 0 < massD B ((f z.1).graph 0) z.2 :=
  over_iff.mpr (s.slices.mono fun _ hi _ ht => (hi.self_of_nhds _ ht).positive)

lemma inv_mass (n : ℕ) : Tame R p n (fun i a t => (massD B ((f i).graph a) t)⁻¹) := by
  apply (s.moment n).inv (s.mass_pos.mono fun _ he => he.ne')
  refine Cost.of_le ((inv_power (during R p) A₀).mul_left (Cost.const _ (2:ℝ))) ?_
  filter_upwards [s.lower,s.mass_pos,(during R p).pos] with z hz hm hp
  have hv : 0 < R.h z.1 ^ A₀ := Real.rpow_pos_of_pos hp _
  change ‖(massD B ((f z.1).graph 0) z.2)⁻¹‖ ≤ ‖2 * (R.h z.1 ^ A₀)⁻¹‖
  rw [Real.norm_of_nonneg (inv_pos.mpr hm).le]
  refine (one_div _).symm.le.trans ((one_div_le_one_div_of_le (half_pos hv) hz).trans ?_)
  rw [show 1 / (R.h z.1 ^ A₀ / 2) = 2 * (R.h z.1 ^ A₀)⁻¹ by field_simp]
  exact le_abs_self _

lemma span (K : ℝ) (n : ℕ) :
    Tame R p n (fun i a => spanD B ((f i).graph a) (R.h i ^ K)) :=
  (s.moment n).mul ((tame_fixed p n (Cost.power R K)).pow 5)

lemma inv_span (K : ℝ) (n : ℕ) :
    Tame R p n (fun i a t => (spanD B ((f i).graph a) (R.h i ^ K) t)⁻¹) := by
  simp only [spanD,mul_inv_rev,← inv_pow]
  exact ((tame_fixed p n (inv_power R K)).pow 5).mul (s.inv_mass n)

end Paths
end Corner.Directional
