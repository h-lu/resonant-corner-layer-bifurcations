module
public import Resonant.ShellMoment.Radial

@[expose] public noncomputable section
namespace Corner.ShellMoment
open Set Filter Topology Metric MeasureTheory
open scoped Classical ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 350000
variable {N n k l : ℕ} {v : Normal} {d : Data N} {R U : Family N}
  {a b c s r t h C M B : ℝ} {x : E N} {ψ f g : Field N}
open Counting
open Shell ShellRadial RadialGround ShellLevels ShellInvariant
variable {F Y u w : Line} {p : Field N} {δ μ L : ℝ} {D : Built v (0 : Field N) R}
open RadialApprox
variable {χ : Line} {I : ℝ} {A : ℝ}

def average (N : ℕ) (F : Line) (h : ℝ) (u : Line) := dot N (mult F h u) u

lemma symm (N : ℕ) (F : Line) (h : ℝ) (u w : Line) :
    dot N (mult F h u) w = dot N (mult F h w) u := by
  apply congrArg (ShellPolar.radialInt N)
  ext r
  simp only [Pi.mul_apply,mult]
  ring

lemma difference (N : ℕ) (hf : Continuous F) (h : ℝ) (hu : ContinuousOn u band)
    (hw : ContinuousOn w band) :
    average N F h u - average N F h w =
      dot N (mult F h u) (u-w) + dot N (mult F h w) (u-w) := by
  rw [average,average,dot_sub_right N hu hw (mult_cont hf hu h),
    dot_sub_right N hu hw (mult_cont hf hw h),symm N F h u w]
  ring

lemma cross_small {g : Line} (hg : ContinuousOn g band) (hu : ContinuousOn u band)
    (hh : 0 < h) (hM : 0 < M) (hC : 0 < C)
    (hm : dot N g g ≤ M) (hc : dot N u u ≤ C*h^2) :
    |dot N g u| ≤ (M+C)*h := by
  have hs := (square_cross N hg hu).trans (mul_le_mul hm hc (dot_nonneg N _) hM.le)
  have ht : M*C ≤ (M+C)^2 := by nlinarith [mul_pos hM hC]
  have he : (dot N g u)^2 ≤ ((M+C)*h)^2 := by
    rw [mul_pow]
    exact hs.trans (by rw [← mul_assoc]; gcongr)
  exact le_of_sq_le_sq (by rwa [_root_.sq_abs]) (by positivity)

lemma compare (hf : Continuous F) (hu : ContinuousOn u band) (hw : ContinuousOn w band)
    (hh : 0 < h) (hM : 0 < M) (hC : 0 < C) (hA : 0 < A)
    (hm : dot N (mult F h u) (mult F h u) ≤ M)
    (ha : dot N (mult F h w) (mult F h w) ≤ A) (hc : dot N (u-w) (u-w) ≤ C*h^2) :
    |average N F h u - average N F h w| ≤ ((M+C)+(A+C))*h := by
  rw [difference N hf h hu hw,add_mul]
  exact (abs_add_le _ _).trans (add_le_add
    (cross_small (mult_cont hf hu h) (hu.sub hw) hh hM hC hm hc)
    (cross_small (mult_cont hf hw h) (hu.sub hw) hh hA hC ha hc))

lemma trial_estimate (hv : Calibrated v) (hc : Cut χ (1/5)) (N : ℕ)
    (hf : Continuous F) (hg : PolynomialGrowth F) :
    ∃ M > 0, ∃ A > 0, ∀ᶠ h in 𝓝[>] (0:ℝ),
      dot N (mult F h (trial v χ h)) (mult F h (trial v χ h)) ≤ M ∧
      |average N F h (trial v χ h) - ∫ s, (v.φ s)^2 * F s| ≤ A*h := by
  have ht := follows hv hc
  have hF := ht.multiplier hf hg
  obtain ⟨M,hM,he⟩ := hF.square N
  obtain ⟨A,hA,hb⟩ := hF.pair ht N
  refine ⟨M,hM,A,hA,he.and ?_⟩
  rw [show (fun s => v.φ s ^ 2 * F s) = (fun s => F s * v.φ s * v.φ s)
    from funext (fun s => by ring)]
  exact hb

end Corner.ShellMoment
