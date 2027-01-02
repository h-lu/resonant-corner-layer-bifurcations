module
public import Resonant.Scalar.Bounds
public import Resonant.Germ.Powers

@[expose] public noncomputable section
namespace Corner.ScalarModel
open Set Filter Topology Metric
open scoped Classical NNReal ENNReal ContDiff
set_option autoImplicit false
set_option maxHeartbeats 300000
open Corner.Germ Quadratic
variable {A : Type} [NormedCommRing A] [NormedAlgebra ℝ A] [CompleteSpace A]


open Away Isolate RankOne
variable {ι : Type} {R : Regime ι} {d M b : ι → ℝ} {T : ι → A →L[ℝ] A}
    {v e : ι → A} {l : ι → A →L[ℝ] ℝ} {K : ℝ}

lemma small_smul {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : ι → E}
    (hd : Cost R true d) (hu : Cost R false u) : Cost R true (fun i => d i • u i) :=
  Cost.of_le (Rate.prod hu hd (Eventually.of_forall fun _ => norm_nonneg _))
    (Eventually.of_forall fun _ => (norm_smul _ _).trans_le (mul_comm ..).le)

namespace Bounds
variable (h : Bounds R M b T v e l)
include h
omit [CompleteSpace A] in
lemma base_flat : Cost (powers R) true
    (fun i => base (epsilon R i) (M i.2) (T i.2) (v i.2) (l i.2)) := by
  have hδ := epsilon_flat R
  have hl := small_smul (E := A →L[ℝ] ℝ) (cost_div hδ (base_cost h.lower)) (base_cost h.test)
  have ht := small_smul (E := A →L[ℝ] A) hδ (base_cost h.operator)
  exact (hδ.prod (hδ.mul (base_cost h.mass))).prod
    ((ht.prod (small_smul hδ (base_cost h.vec))).prod hl)

omit [CompleteSpace A] in
lemma params_flat : Cost (powers R) true
    (fun i => scaled (epsilon R i) (M i.2) (b i.2) (T i.2) (v i.2) (e i.2) (l i.2)) := by
  have h₁ : Cost (powers R) true (fun i =>
      forcing (epsilon R i) (M i.2) (T i.2) (e i.2) (l i.2)) :=
    power_flat (Eventually.of_forall fun K => h.noise (inv_power R K))
  have h₂ : Cost (powers R) true (fun i => b i.2 / (M i.2 * epsilon R i ^ 5)) :=
    power_flat (Eventually.of_forall fun K => cost_div h.slope
      (poly_inv_mul h.lower (poly_inv_pow (inv_power R K) 5)))
  exact (h.base_flat.prod h₁).prod h₂
end Bounds

end Corner.ScalarModel
