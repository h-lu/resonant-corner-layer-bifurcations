module
public import Resonant.Germ.Orientation
public import Resonant.RankOne.Ranges

@[expose] public noncomputable section
namespace Corner.Germ
open Set Filter Topology Metric
open scoped Classical NNReal ENNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]


open scoped ContDiff
open Away Isolate RankOne
variable {ι : Type} {R : Regime ι} {u v : ι → E}
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F}
  {b : Bool} {y z : ι → ℝ}

omit [NormedSpace ℝ E] in
lemma poly {p : E} (hu : Tendsto u R.l (𝓝 p)) : Cost R false u :=
  Cost.of_le (Rate.const R (show 0 ≤ ‖p‖ + 1 by positivity))
    (hu.norm.eventually (Iic_mem_nhds (lt_add_one _)))

lemma flat_comp (hf : ContDiffAt ℝ ω f 0) (hu : Tendsto u R.l (𝓝 0))
    (hv : Tendsto v R.l (𝓝 0)) (hd : Cost R true (fun i => u i - v i)) :
    Cost R true (fun i => f (u i) - f (v i)) := by
  obtain ⟨K,t,ht,hK⟩ := (hf.of_le (show 1 ≤ (ω:ℕ∞ω) by simp)).exists_lipschitzOnWith
  apply Cost.of_le (Rate.prod (Rate.const R K.coe_nonneg) hd (Eventually.of_forall fun _ => norm_nonneg _))
  filter_upwards [hu.eventually (eventually_mem_set.mpr ht),
    hv.eventually (eventually_mem_set.mpr ht)] with i hi hj
  rw [← dist_eq_norm,← dist_eq_norm]
  exact hK.dist_le_mul _ hi _ hj

lemma flat_zero_section (hf : ContDiffAt ℝ ω f 0) (hu : Tendsto u R.l (𝓝 0))
    (hv : Tendsto v R.l (𝓝 0)) (hd : Cost R true (fun i => u i - v i))
    (he : ∀ᶠ i in R.l, f (v i) = 0) : Cost R true (fun i => f (u i)) :=
  (flat_comp hf hu hv hd).congr (he.mono fun _ hi => by simp only [hi,sub_zero])

lemma flat_square (hz : Cost R true z) (he : ∀ᶠ i in R.l, y i ^ 2 = -z i) :
    Cost R true y := by
  intro k
  filter_upwards [hz (k*↑(2:ℕ)),he,R.pos] with i hi he hp
  rw [Real.rpow_mul_natCast hp.le k 2] at hi
  rw [← norm_neg (z i),← he,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)] at hi
  rw [Real.norm_eq_abs]
  exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp ((sq_abs _).le.trans hi)

lemma poly_pow (hz : Cost R false z) (n : ℕ) : Cost R false (fun i => z i ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using Cost.const R (1:ℝ)
  | succ n ih => simpa only [pow_succ] using ih.mul hz

lemma cost_div (hz : Cost R b z) (hy : Cost R false (fun i => (y i)⁻¹)) :
    Cost R b (fun i => z i / y i) := by simpa only [div_eq_mul_inv] using hz.mul hy

lemma poly_inv_pow (hz : Cost R false (fun i => (z i)⁻¹)) (n : ℕ) :
    Cost R false (fun i => (z i ^ n)⁻¹) := by simpa only [inv_pow] using poly_pow hz n

lemma poly_inv_mul (hz : Cost R false (fun i => (z i)⁻¹))
    (hy : Cost R false (fun i => (y i)⁻¹)) : Cost R false (fun i => (z i*y i)⁻¹) := by
  simpa only [mul_inv] using hz.mul hy

end Corner.Germ
