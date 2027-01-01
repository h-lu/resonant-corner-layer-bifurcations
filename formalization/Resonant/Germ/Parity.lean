module
public import Resonant.Germ.Division
public import Mathlib.Analysis.Complex.Basic

@[expose] public noncomputable section
namespace Corner.Germ
open Set Filter Topology Metric
open scoped Classical NNReal ENNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]


variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜] [CompleteSpace 𝕜]
    {z : 𝕜} {x : E}

lemma parity (ν : ℕ → ℕ) (a : Series) (hz : ‖z‖ < 1) :
    eval ν a z = eval (fun k => ν (2*k)) a (z^2) +
      z * eval (fun k => ν (2*k+1)) a (z^2) := by
  have hs : ‖z^2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hz (by decide)
  apply (has ν a hz).unique
  apply HasSum.even_add_odd
  · simp only [pow_mul]
    exact has _ _ hs
  · simp only [pow_add,pow_one,pow_mul, mul_right_comm _ z, mul_assoc]
    simpa only [mul_comm z, mul_assoc] using (has (fun k => ν (2*k+1)) a hs).mul_left z

lemma parity_tail (a : Series) (hz : ‖z‖ < 1) :
    eval id a z = algebraMap ℝ 𝕜 (a 0) + z * eval (fun k => 2*k+1) a (z^2) +
      z^2 * eval (fun k => 2*k+2) a (z^2) := by
  rw [shift id a hz,parity (fun k => id (k+1)) a hz]
  simp only [id_eq]
  ring

lemma star_eval {z : ℂ} (ν : ℕ → ℕ) (a : Series) (hz : ‖z‖ < 1) :
    eval ν a (star z) = star (eval ν a z) := by
  apply (has ν a (show ‖star z‖ < 1 by simpa)).unique
  simpa only [Complex.coe_algebraMap,star_mul',star_pow,Complex.star_def,
    Complex.conj_ofReal] using (has ν a hz).star

lemma real_eval (ν : ℕ → ℕ) (a : Series) {z : ℝ} (hz : ‖z‖ < 1) :
    eval ν a (z : ℂ) = ((eval ν a z : ℝ) : ℂ) := by
  have h := has ν a (show ‖(z:ℂ)‖ < 1 by simpa)
  apply HasSum.unique h
  have he := (has ν a hz).map Complex.ofRealHom Complex.continuous_ofReal
  simpa [Function.comp_def] using he

lemma extend {f : E × ℝ → ℝ} (hf : AnalyticAt ℝ f 0) :
    ∃ r > (0:ℝ), ∃ a : E → Series, AnalyticAt ℝ a 0 ∧
      ∀ᶠ z in 𝓝 (0 : E × ℝ), eval id (a z.1) (z.2/r) = f z := by
  obtain ⟨r,hr,a,ha,he⟩ := along hf
  refine ⟨r,hr,a,ha,?_⟩
  filter_upwards [he,scale_small r] with z hz hs
  exact (has id _ hs).unique hz

end Corner.Germ
