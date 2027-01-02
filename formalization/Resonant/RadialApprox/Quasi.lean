module
public import Resonant.RadialApprox.Pair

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

def error (N : ℕ) (h L : ℝ) (V : Line) (w : Line) (a : ℝ) :=
  op N h L V w - a • w

structure Quasi (N : ℕ) (h L : ℝ) (V : Line) (w : Line) (a C : ℝ) : Prop where
  prof : Profile w
  sign : ∀ r ∈ band, 0 ≤ w r
  mass : |dot N w w - 1| ≤ C*h
  shift : |dot N (error N h L V w a) w| ≤ C*h^2
  square : dot N (error N h L V w a) (error N h L V w a) ≤ C*h^2

lemma TestEstimates.combine (he : TestEstimates N w f g C h) (hh : 0 < h)
    (hM : 0 ≤ M) (hL : |L| ≤ M) :
    |dot N (h • (f + L • g)) w| ≤ ((1+M)*C)*h^2 ∧
    dot N (h • (f + L • g)) (h • (f + L • g)) ≤ 2*((1+M^2)*C)*h^2 := by
  have hc : ContinuousOn (L • g) band := continuousOn_const.mul he.cg
  constructor
  · rw [dot_smul,dot_add N he.cf hc he.reg.cont,dot_smul,abs_mul,abs_of_pos hh]
    refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) hh.le).trans ?_
    rw [abs_mul]
    have hb := mul_le_mul hL he.second (abs_nonneg _) hM
    refine (mul_le_mul_of_nonneg_left (add_le_add he.first hb) hh.le).trans_eq ?_
    ring
  rw [dot_scale]
  refine (mul_le_mul_of_nonneg_left (square_plus N he.cf hc) (sq_nonneg _)).trans ?_
  rw [dot_scale]
  have hb := mul_le_mul (show L^2 ≤ M^2 by rw [← _root_.sq_abs L]; gcongr) he.sqg
    (dot_nonneg N _) (sq_nonneg _)
  have ha := mul_le_mul_of_nonneg_left (add_le_add he.sqf hb) (sq_nonneg h)
  linarith only [ha]

lemma trial_cut : ∃ χ, Cut χ (1/5) ∧ ∀ t, 0 ≤ χ t := by
  obtain ⟨χ,hχ⟩ := RefBuild.gate_exists (a := (1:ℝ)/20) (b := 1/10) (by norm_num) (by norm_num)
  exact ⟨χ,(Velocity.cutoff (d := shell 2) (by norm_num : (0:ℝ) < 1/20)
    hχ (by norm_num [shell])).cut,hχ.lo⟩

lemma quasi (hN : 2 ≤ N) (hv : Calibrated v) (D : Built v (0 : Field N) R)
    (hc : Cut χ (1/5)) (hs : ∀ t, 0 ≤ χ t) (hM : 0 ≤ M) :
    ∃ C > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ L, |L| ≤ M →
      Quasi N h L (ShellInvariant.potential R h) (trial v χ h) (L-v.a) C := by
  obtain ⟨C,hC,he⟩ := estimates hN hv D hc
  refine ⟨C + (1+M)*C + 2*((1+M^2)*C),by positivity,?_⟩
  filter_upwards [he,self_mem_nhdsWithin] with h he hh L hL
  change 0 < h at hh
  obtain ⟨ha,hb⟩ := he.combine hh hM hL
  have h1 : 0 < (1+M)*C := by positivity
  have h2 : 0 < 2*((1+M^2)*C) := by positivity
  refine ⟨he.reg,fun r _ => div_nonneg (mul_nonneg (hs _) (hv.pos _).le)
    (Real.sqrt_nonneg _),he.mass.trans (mul_le_mul_of_nonneg_right (by linarith) hh.le),?_,?_⟩
  · rw [error,error_identity v R χ L hh]
    exact ha.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
  rw [error,error_identity v R χ L hh]
  exact hb.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))

end Corner.RadialApprox
