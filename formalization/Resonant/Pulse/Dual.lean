module
public import Resonant.Inverse.Basic
public import Corner.Pulses
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

@[expose] public noncomputable section
namespace Corner.Pulse
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 550000
open scoped ContDiff
open MeasureTheory TopologicalSpace
open scoped RealInnerProductSpace
variable {N : ℕ} {d e : Data N} {x y : E N} {D : Set (E N)} {p : Pulses N}
  {i j n k M : ℕ} {a b c h r s t C ε L A : ℝ} {H : ℕ → ℝ}
  {v : Normal} {U V : Family N} {f g u w χ η : Line} {q : Field N}
  {ι : Type} {l : Filter ι}


open Tangential.LineForm Energy

lemma parts (hu : ContDiff ℝ 1 u) (hf : ContDiff ℝ 1 f) (hs : HasCompactSupport f) :
    (∫ t, u t * deriv f t) = -∫ t, deriv u t * f t := by
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (v := (1:ℝ))
    (((hu.continuous_deriv (by decide)).mul hf.continuous).integrable_of_hasCompactSupport hs.mul_left)
    ((hu.continuous.mul (hf.continuous_deriv (by decide))).integrable_of_hasCompactSupport
      hs.deriv.mul_left)
    ((hu.continuous.mul hf.continuous).integrable_of_hasCompactSupport hs.mul_left)
    (fun x _ => hu.differentiable (by decide) x) (fun x _ => hf.differentiable (by decide) x)

lemma twice (hu : ContDiff ℝ 2 u) (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) :
    (∫ t, iteratedDeriv 2 f t * u t) = ∫ t, deriv (deriv u) t * f t := by
  have hu₁ := (show ContDiff ℝ (1+1) u from hu).deriv'
  have hf₁ := (show ContDiff ℝ (1+1) f from hf.of_le (by simp)).deriv'
  simp only [iteratedDeriv_succ,iteratedDeriv_zero]
  rw [show (fun t => deriv (deriv f) t * u t) = fun t => u t * deriv (deriv f) t from
    funext fun _ => mul_comm ..,parts (hu.of_le (by decide)) hf₁ hs.deriv,
    parts hu₁ (hf.of_le (by simp)) hs,neg_neg]

lemma dual (hv : Calibrated v) :
    ∃ u, ShiftedSolve v.lower (fun t => v.φ t^2) u 0 ∧
      ∀ χ, ContDiff ℝ ∞ χ → HasCompactSupport χ →
        ∃ w, ShiftedSolve v.lower (iteratedDeriv 2 χ) w 0 ∧
          (∫ t, v.φ t^2 * w t) = ∫ t, deriv (deriv u) t * χ t := by
  obtain ⟨B,d,hs⟩ := shift hv.lower
  have hc : Continuous (fun t => v.φ t^2) := hv.smooth.continuous.pow _
  have hi := (hv.tail.value.pow (by decide : 0 < 2)).mem hc
  obtain ⟨u,hu,hu',_⟩ := solve hs hv.no_zero hc hi
  refine ⟨_,hu',fun χ hχ hk => ?_⟩
  have hd : Continuous (iteratedDeriv 2 χ) := hχ.continuous_iteratedDeriv 2 (by simp)
  have hk' : HasCompactSupport (iteratedDeriv 2 χ) := by
    simpa only [iteratedDeriv_succ,iteratedDeriv_zero] using hk.deriv.deriv
  have hm : MemLp (iteratedDeriv 2 χ) 2 volume := hd.memLp_of_hasCompactSupport hk'
  obtain ⟨w,hw,hw',_⟩ := solve hs hv.no_zero hd hm
  refine ⟨_,hw',?_⟩
  rw [← twice hu'.1 hχ hk,← inner_ae hi.coeFn_toLp (rep_ae w),
    ← inner_ae hm.coeFn_toLp (rep_ae u),← hu,← hw,real_inner_comm w u,
    real_inner_comm (J B w) (J B u)]

end Corner.Pulse
