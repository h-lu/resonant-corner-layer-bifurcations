module
public import Resonant.RadialApprox.Limits

@[expose] public noncomputable section
namespace Corner.RadialApprox
open Set Filter Topology Metric MeasureTheory
open scoped Classical ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 350000
variable {N n k : ℕ} {v : Normal} {R : Family N} {a b c s r t h : ℝ}
  {i j : Bool} {f g u w : Line} {U V W : ℝ → Line} {K S : Set ℝ}
open Velocity
open ShellPolar ShellRadial RadialGround
open ShellInvariant ScaledLine
variable {D : Built v (0 : Field N) R} {χ η : Line} {L μ ν δ M : ℝ}

lemma normal_odd (hN : 2 ≤ N) (hv : Calibrated v) (D : Built v (0 : Field N) R) :
    Function.Odd (oddPart D) := by
  intro s
  rw [oddPart,oddPart,line_odd hN hv D,hv.even,deriv_odd hv.even]
  ring

lemma angular_odd (hv : Calibrated v) : Function.Odd (fun s => -2*s*v.φ s) := by
  intro s
  simp only [hv.even _]
  ring

lemma cancel (hf : Function.Odd f) (hg : Function.Even g) :
    (∫ s, f s * g s) = 0 := by
  have he := Measure.integral_comp_mul_left (fun s => f s * g s) (-1:ℝ)
  simp only [one_mul,hf _,hg _,neg_mul,integral_neg,inv_neg,inv_one,
    abs_neg,abs_one,one_smul] at he
  linarith

lemma paired_odd (hv : Calibrated v) (hc : Cut χ (1/5)) (hu : Follows U f)
    (hf : Function.Odd f) (N : ℕ) :
    ∃ c > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), |dot N (U h) (trial v χ h)| ≤ c*h := by
  simpa only [cancel hf hv.even,sub_zero] using hu.pair (follows hv hc) N

structure TestEstimates (N : ℕ) (w f g : Line) (C h : ℝ) : Prop where
  reg : Profile w
  cf : ContinuousOn f band
  cg : ContinuousOn g band
  mass : |dot N w w - 1| ≤ C*h
  first : |dot N f w| ≤ C*h
  second : |dot N g w| ≤ C*h
  sqf : dot N f f ≤ C
  sqg : dot N g g ≤ C

lemma estimates (hN : 2 ≤ N) (hv : Calibrated v) (D : Built v (0 : Field N) R)
    (hc : Cut χ (1/5)) :
    ∃ C > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), TestEstimates N (trial v χ h) (normalError v R χ h)
      (angularError v χ h) C h := by
  have hf := normal_follows hN hv D hc
  have hg := angular_follows hv hc
  obtain ⟨a,ha,he⟩ := trial_mass hv hc N
  obtain ⟨b,hb,hb'⟩ := paired_odd hv hc hf (normal_odd hN hv D) N
  obtain ⟨c,hc',hc''⟩ := paired_odd hv hc hg (angular_odd hv) N
  obtain ⟨p,hp,hp'⟩ := hf.square N
  obtain ⟨q,hq,hq'⟩ := hg.square N
  refine ⟨a+b+c+p+q,by positivity,?_⟩
  filter_upwards [he,hb',hc'',hp',hq',hf.2,hg.2,self_mem_nhdsWithin] with h h₁ h₂ h₃ h₄ h₅ h₆ h₇ hh
  refine ⟨trial_profile hv hc h,h₆,h₇,?_,?_,?_,by linarith,by linarith⟩
  · exact h₁.trans (mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hh))
  · exact h₂.trans (mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hh))
  exact h₃.trans (mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hh))

end Corner.RadialApprox
