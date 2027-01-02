module
public import Resonant.ShapeZone.Zone

@[expose] public noncomputable section
namespace Corner.ShapeZone
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {v : Normal} {P : Revolution} {K I : Set ℝ}
  {a b h t x z r s c C ρ ε δ : ℝ} {S : Scale} {l k m n : ℕ} {p q : Plane}
open ShapeStrip GroundBand Rayleigh ShapePair Away Mixed JetPull
open PairResolvent (coercive)
open ShapeCount (Ready)
variable {B : Block v P} {σ τ : Bool} {γ D A : ℝ}
  {ι : Type} {R : Regime ι} {d : ι → ℝ} {N M : ι → ℕ}

lemma step_eq (hp : h ≠ 0) : step ρ n = h / momentum ρ h n := by
  rw [step,momentum,mul_assoc,div_mul_eq_div_div,div_self hp,one_div]

lemma step_pos (hp : 0 < ρ) (hn : n ≠ 0) : 0 < step ρ n := by
  unfold step; positivity

lemma scaled_step (hp : 0 < ρ) (hh : 0 < h) (hn : h^(-1/3:ℝ) ≤ 2*(n:ℝ)) :
    step ρ n ≤ (2*ρ⁻¹)*h^(1/3:ℝ) := by
  rw [show (-1/3:ℝ) = -(1/3:ℝ) by ring,Real.rpow_neg hh.le] at hn
  have hn' : 0 < (n:ℝ) := pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) hn)
    (by norm_num)
  rw [inv_le_iff_one_le_mul₀ (by positivity)] at hn
  rw [step,inv_le_iff_one_le_mul₀ (by positivity)]
  convert hn using 1
  field_simp

namespace Zone
variable (Z : Zone v K γ d R N M) (H : Ready B K S γ C ε)
include Z H

lemma inv : Cost R false (fun i => (d i)⁻¹) := by
  obtain ⟨D,hD,hb⟩ := SmallBand.uniform_inverse B
  apply Cost.of_le (Rate.const R hD.le)
  filter_upwards [Z.inside H,Z.pos H] with i hi hp
  rw [Real.norm_of_nonneg (by positivity)]
  exact hb _ (interior_subset hi)

lemma k_pos : ∀ᶠ i in R.l, 0 < momentum (d i) (R.h i) (N i) := by
  filter_upwards [Z.pos H,R.pos,Z.nonzero] with i hp hh hn
  unfold momentum; positivity

omit H in
lemma k_le : ∀ᶠ i in R.l, momentum (d i) (R.h i) (N i) ≤ ceiling v γ :=
  Z.bound.mono fun _ hi => (caps hi).1

lemma cost_n : Cost R false (fun i => (N i:ℝ)) := by
  apply Cost.of_le (((Isolate.inv R).mul (Z.inv H)).mul (Cost.const R (ceiling v γ)))
  filter_upwards [Z.k_le,Z.pos H,R.pos] with i hi hp hh
  rw [Real.norm_of_nonneg (by positivity),Real.norm_eq_abs]
  apply le_trans _ (le_abs_self _)
  rw [← mul_inv,← div_eq_inv_mul,le_div_iff₀' (by positivity)]
  exact hi

omit H in
lemma cost_m : Cost R false (fun i => (M i:ℝ)) := by
  apply Cost.of_le ((Isolate.inv R).mul (Cost.const R (ceiling v γ)))
  filter_upwards [Z.bound,R.pos] with i hi hh
  rw [Real.norm_of_nonneg (by positivity),Real.norm_eq_abs]
  apply le_trans _ (le_abs_self _)
  rw [← div_eq_inv_mul,le_div_iff₀' hh]
  exact (caps hi).2

lemma coercivity : Cost R false (fun i => (coercive (d i) (R.h i))⁻¹) := by
  have ha := ShapeBox.grow ((Isolate.inv R).mul (Z.inv H)) 2
  apply Cost.of_le ((Cost.const R (2:ℝ)).mul ((Cost.const R (1:ℝ)).add ha))
  filter_upwards [Z.pos H,R.pos] with i hp hh
  rw [Real.norm_of_nonneg (inv_pos.mpr (PairResolvent.coercive_pos hp hh)).le,Real.norm_eq_abs]
  apply le_trans _ (le_abs_self _)
  rw [PairResolvent.coercive,inv_div,div_eq_mul_inv,← mul_inv,inv_pow]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rcases le_total (1:ℝ) ((R.h i * d i)^2) with h|h
  · rw [min_eq_left h,inv_one]; exact le_add_of_nonneg_right (by positivity)
  rw [min_eq_right h]; exact le_add_of_nonneg_left zero_le_one

lemma step_bound : ∃ D > 0, ∀ᶠ i in R.l, step (d i) (N i) ≤ D * R.h i^(1/3:ℝ) := by
  obtain ⟨D,hD,hb⟩ := SmallBand.uniform_inverse B
  refine ⟨2*D,by positivity,?_⟩
  filter_upwards [Z.pos H,R.pos,Z.high,Z.inside H] with i hp hh hn hr
  exact (scaled_step hp hh hn).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hb _ (interior_subset hr)) (by norm_num)) (by positivity))

lemma step_zero : Tendsto (fun i => step (d i) (N i)) R.l (𝓝 0) := by
  obtain ⟨D,_,hb⟩ := Z.step_bound H
  apply squeeze_zero' _ hb
  · simpa only [mul_zero] using (R.rpow (by norm_num : (0:ℝ) < 1/3)).const_mul D
  exact ((Z.pos H).and Z.nonzero).mono fun _ hi => (step_pos hi.1 hi.2).le

end Zone

end Corner.ShapeZone
