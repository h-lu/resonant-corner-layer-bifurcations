module
public import Resonant.Germ.Stretch
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.Deriv.CompMul

@[expose] public noncomputable section
namespace Corner.Germ
open Set Filter Topology Metric
open scoped Classical NNReal ENNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]


open scoped ContDiff

lemma change_scale (c : ℂ) (F : ℂ → ℂ) (k : ℕ) :
    iteratedDeriv k (fun z => F (c*z)) = (fun z => c^k * iteratedDeriv k F (c*z)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    funext z
    rw [iteratedDeriv_succ,ih,deriv_const_mul_field,deriv_comp_mul_left,
      smul_eq_mul,iteratedDeriv_succ,pow_succ,mul_assoc]

lemma complex_partial {F : E × ℂ → ℂ} {p : E} {z : ℂ}
    (hr : ContDiffAt ℝ ω F (p,z)) (hc : AnalyticAt ℂ (fun u => F (p,u)) z) :
    deriv (fun u => F (p,u)) z = fderiv ℝ F (p,z) (0,1) := by
  have h₁ := (hr.differentiableAt (by simp)).hasFDerivAt.comp z
    ((hasFDerivAt_const (𝕜 := ℝ) p z).prodMk (hasFDerivAt_id (𝕜 := ℝ) z))
  have h₂ := hc.differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ
  have hi := DFunLike.congr_fun (h₂.unique h₁) 1
  simpa using! hi

namespace Expansion
variable {f : E × ℝ → ℝ} (e : Expansion f)

def coeffD (k : ℕ) (z : E × ℂ) := iteratedDeriv k (e.level z.1) z.2

lemma analytic_coeff {p : E} {z : ℂ} (hz : ‖z‖ < e.r) (k : ℕ) :
    AnalyticAt ℂ (iteratedDeriv k (e.level p)) z := by
  induction k with
  | zero => rw [iteratedDeriv_zero]; exact e.level_hol p hz
  | succ k ih =>
    rw [iteratedDeriv_succ]
    exact ih.deriv

lemma regular_coeff (k : ℕ) : ContDiffAt ℝ ω (e.coeffD k) 0 := by
  induction k with
  | zero =>
    rw [show e.coeffD 0 = Function.uncurry e.level from by
      funext z; simp [coeffD,Function.uncurry_def]]
    exact e.regularLevel.contDiffAt
  | succ k ih =>
    have h := (ih.fderiv_right (m := ω) (by simp)).clm_apply
      (contDiffAt_const (c := ((0,1) : E × ℂ)))
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [ih.eventually (by simp),continuousAt_snd.norm.eventually
      (gt_mem_nhds (show ‖(0:E × ℂ).2‖ < e.r by simpa using e.pos))] with z hz hr
    rw [coeffD,iteratedDeriv_succ]
    exact complex_partial (F := e.coeffD k) hz (e.analytic_coeff hr k)

lemma extended_deriv (k : ℕ) (p : E) (s : ℝ) (z : ℂ) :
    iteratedDeriv k (e.extended p s) z =
      (s:ℂ) * ((↑(s⁻¹):ℂ)^k * e.coeffD k (p,(↑(s⁻¹):ℂ)*z)) := by
  rw [show e.extended p s = (fun u => (s:ℂ) * e.level p ((↑(s⁻¹):ℂ)*u)) by
    ext u; simp only [extended,Complex.ofReal_inv,div_eq_mul_inv,mul_comm _ u]]
  rw [iteratedDeriv_const_mul_field,change_scale]
  rfl
end Expansion
end Corner.Germ
