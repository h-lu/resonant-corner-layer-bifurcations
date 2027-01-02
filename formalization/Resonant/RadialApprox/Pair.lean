module
public import Resonant.RadialApprox.Cancellation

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
variable {C : ℝ} {V₀ : Line}

lemma dot_add (N : ℕ) (hf : ContinuousOn f band) (hg : ContinuousOn g band)
    (hu : ContinuousOn u band) : dot N (f+g) u = dot N f u + dot N g u := by
  rw [dot,add_mul,rad_add N (hf.mul hu) (hg.mul hu),dot,dot]

lemma dot_sub_right (N : ℕ) (hf : ContinuousOn f band) (hg : ContinuousOn g band)
    (hu : ContinuousOn u band) : dot N u (f-g) = dot N u f - dot N u g := by
  rw [dot_comm,dot_sub N hf hg hu,dot_comm N f,dot_comm N g]

lemma dot_smul_right (N : ℕ) (f g : Line) (c : ℝ) : dot N f (c • g) = c * dot N f g := by
  rw [dot_comm,dot_smul,dot_comm N g]

lemma dot_scale (N : ℕ) (f : Line) (c : ℝ) :
    dot N (c • f) (c • f) = c^2 * dot N f f := by
  rw [dot_smul,dot_smul_right,sq,mul_assoc]

lemma square_minus (N : ℕ) (hf : ContinuousOn f band) (hg : ContinuousOn g band) (a : ℝ) :
    dot N (f-a • g) (f-a • g) = dot N f f - 2*a*dot N f g + a^2 * dot N g g := by
  have ha : ContinuousOn (a • g) band := continuousOn_const.mul hg
  rw [dot_sub N hf ha (hf.sub ha),dot_sub_right N hf ha hf,dot_sub_right N hf ha ha,
    dot_scale,dot_smul_right,dot_smul,dot_comm N g f]
  ring

lemma square_plus (N : ℕ) (hf : ContinuousOn f band) (hg : ContinuousOn g band) :
    dot N (f+g) (f+g) ≤ 2*(dot N f f + dot N g g) := by
  have hn := dot_nonneg N (f-g)
  rw [dot_sub N hf hg (hf.sub hg),dot_sub_right N hf hg hf,
    dot_sub_right N hf hg hg,dot_comm N g f] at hn
  rw [dot_add N hf hg (hf.add hg),dot_comm N f,dot_comm N g,
    dot_add N hf hg hf,dot_add N hf hg hg,dot_comm N g f]
  linarith

lemma sq_control (N : ℕ) (hf : ContinuousOn f band) (hg : ContinuousOn g band)
    (hδ : 0 < δ) (he : δ * dot N g g ≤ dot N f g) :
    δ * dot N f g ≤ dot N f f := by
  have hn := dot_nonneg N (f-δ • g)
  rw [square_minus N hf hg] at hn
  linarith only [hn,mul_le_mul_of_nonneg_left he hδ.le]

lemma square_cross (N : ℕ) (hf : ContinuousOn f band) (hg : ContinuousOn g band) :
    dot N f g ^ 2 ≤ dot N f f * dot N g g := by
  have ha (a : ℝ) := (dot_nonneg N (f-a • g)).trans_eq (square_minus N hf hg a)
  by_cases hh : dot N g g = 0
  · have he (b : ℝ) : b * (dot N f g) ≤ dot N f f := by
      have h₀ := ha (b/2)
      rw [hh,mul_zero] at h₀
      linarith
    have hz : dot N f g = 0 := by
      by_contra hne
      have h₀ := he ((dot N f f + 1) / dot N f g)
      rw [div_mul_cancel₀ _ hne] at h₀
      linarith
    rw [hz,hh,zero_pow (by decide : 2 ≠ 0),mul_zero]
  have hp := lt_of_le_of_ne (dot_nonneg N g) (Ne.symm hh)
  have ht := ha (dot N f g / dot N g g)
  field_simp at ht
  linarith

end Corner.RadialApprox
