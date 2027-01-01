module
public import Resonant.Annulus.Fields
public import Resonant.Locality.Wave
public import Mathlib.Analysis.Calculus.Deriv.Support

@[expose] public noncomputable section
namespace Corner.Annulus
open Set Filter Topology Metric
open scoped ContDiff Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 450000
open MeasureTheory Physical Outside Locality
variable {N : ℕ} {d : Data N} {D : Set (E N)} {x y : E N}
  {v : Normal} {p : Pulses N} {U V : Family N} {g f φ ψ : Field N} {χ χ₁ χ₂ : Line}
  {i j n k J : ℕ} {a b c ρ r s t h C L γ ε K P : ℝ} {T : Collar d}
  {H : ℕ → ℝ} {Y : Set (Field N)} {ι : Type}
open Away Reduce Folds Nonlinear RankOne
variable {R : Regime ι} {B : Base N} {Ψ : ι → Field N} {l : ι → ℝ}

lemma direction (hf : ContDiff ℝ ∞ f) (hc : ContDiff ℝ ∞ χ) (h : ℝ) (j : Fin N) :
    dir (rescale χ f h) j = h⁻¹ • (dir f j * rescale (deriv χ) f h) := by
  funext x
  have h₁ := ((hf.differentiable (by simp) x).hasFDerivAt.const_mul h⁻¹)
  have h₂ := (hc.differentiable (by simp) (h⁻¹*f x)).hasDerivAt.comp_hasFDerivAt x h₁
  have he := DFunLike.congr_fun h₂.fderiv (standard j)
  simp only [Function.comp_def,inv_mul_eq_div] at he
  refine he.trans ?_
  simp [dir,Flatten.D,rescale,div_eq_mul_inv]
  ring

lemma rescale_cost (R : Regime ι) (B : Base N) (hf : ContDiff ℝ ∞ f)
    (hc : ContDiff ℝ ∞ χ) (hs : HasCompactSupport χ) :
    Cost R false (fun i => trace B (rescale χ f (R.h i))) := by
  have hreg (i) : Smooth B.d.closed (rescale χ f (R.h i)) :=
    fun _ _ => (rescale_reg hc hf _).contDiffAt
  obtain ⟨C,hC⟩ := hs.exists_bound_of_continuous hc.continuous
  refine Cost.of_le (Rate.const R (abs_nonneg C)) (Eventually.of_forall fun i => ?_)
  apply (ContinuousMap.norm_le _ (abs_nonneg _)).mpr
  intro x
  rw [← trace_eq B (hreg i) x]
  exact (hC _).trans (le_abs_self _)

lemma rescale_jets (R : Regime ι) (B : Base N) (hf : ContDiff ℝ ∞ f)
    (hc : ContDiff ℝ ∞ χ) (hs : HasCompactSupport χ) (n : ℕ) :
    Away.Jets R false n (fun i => trace B (rescale χ f (R.h i))) := by
  have hreg (i) : Smooth B.d.closed (rescale χ f (R.h i)) :=
    fun _ _ => (rescale_reg hc hf _).contDiffAt
  induction n generalizing χ with
  | zero => exact rescale_cost R B hf hc hs
  | succ n ih =>
    refine ⟨rescale_cost R B hf hc hs,fun j i => trace B (dir (rescale χ f (R.h i)) j),Eventually.of_forall
      fun i => trace_grad (hreg i) (trace_eq _ (hreg i)),fun j => ?_⟩
    have hd : ContDiff ℝ ∞ (deriv χ) := (contDiff_infty_iff_deriv.mp hc).2
    have hj := ih hd hs.deriv (fun _ _ _ => (rescale_reg hd hf _).contDiffAt)
    have he : Smooth B.d.closed (dir f j) := dir_smooth (fun _ _ => hf.contDiffAt) j
    refine (((Jets.smooth R n he).mul hj).smul (Isolate.inv R)).congr ?_
    filter_upwards with i
    ext x
    rw [← trace_eq B (dir_smooth (hreg i) j) x,direction hf hc,Pi.smul_apply,Pi.mul_apply,
      ContinuousMap.smul_apply,ContinuousMap.mul_apply,
      ← trace_eq B (fun _ _ => (rescale_reg hd hf (R.h i)).contDiffAt) x]
    rfl

end Corner.Annulus
