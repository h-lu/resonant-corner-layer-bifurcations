module
public import Resonant.ShellMoment.Comparison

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

theorem average_estimate (hN : 3 ≤ N) (hv : Calibrated v) (D : Built v (0 : Field N) R)
    (hc : Cut χ (1/5)) (hC : 0 < C) (hf : Continuous F) (hg : PolynomialGrowth F) :
    ∃ A > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ δ, ∀ S : System N h (R h) (ShellInvariant.potential R h) δ,
      Accurate v χ C S → ∀ l, S.val l ≤ 1 → h^2 * Harmonic.eigen N l ≤ v.a + δ/2 →
      |average N F h (S.state l) - ∫ s, (v.φ s)^2 * F s| ≤ A*h := by
  obtain ⟨M,hM,he⟩ := weighted hN hv D hf hg
  obtain ⟨B,hB,A,hA,ht⟩ := trial_estimate hv hc N hf hg
  refine ⟨((M+C)+(B+C))+A,by positivity,?_⟩
  filter_upwards [he,ht,self_mem_nhdsWithin] with h he ht hh δ S ha l hl hL
  have hk := compare hf (S.ground l).cont (trial_profile hv hc h).cont hh hM hC hB
    (he δ S l hl) ht.1 (ha l hL).2.2
  rw [add_mul]
  exact (abs_sub_le _ (average N F h (trial v χ h)) _).trans (add_le_add hk ht.2)

def leading (I : ℝ) (Y : Line) : Line := fun s => (-2/I)*Y s

lemma leading_integral (hi : I ≠ 0) (he : I = 2 * ∫ s, (v.φ s)^2 * Y s) :
    (∫ s, (v.φ s)^2 * leading I Y s) = -1 := by
  simp only [leading,mul_left_comm (v.φ _ ^ 2) (-2/I),integral_const_mul]
  have hs : (∫ s, v.φ s ^ 2 * Y s) = I/2 := by linarith
  rw [hs]
  field_simp

theorem negative (hN : 3 ≤ N) (hv : Calibrated v) (D : Built v (0 : Field N) R)
    (hc : Cut χ (1/5)) (hC : 0 < C) (hy : Continuous Y) (hp : PolynomialGrowth Y)
    (hi : I ≠ 0) (he : I = 2 * ∫ s, (v.φ s)^2 * Y s) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ δ, ∀ S : System N h (R h) (ShellInvariant.potential R h) δ,
      Accurate v χ C S → ∀ l, S.val l ≤ 1 → h^2 * Harmonic.eigen N l ≤ v.a + δ/2 →
      average N (leading I Y) h (S.state l) ∈ Icc (-3/2) (-1/2) := by
  obtain ⟨A,hA,ht⟩ := average_estimate hN hv D hc hC (F := leading I Y)
    (continuous_const.mul hy) (hp.constant_mul _)
  filter_upwards [ht,NormalGap.tiny_mul (by norm_num : (0:ℝ)<1/2) A]
    with h ht hh δ S ha l hl hL
  have hu := ht δ S ha l hl hL
  rw [leading_integral hi he] at hu
  obtain ⟨hb,hb'⟩ := abs_le.mp hu
  constructor <;> linarith

end Corner.ShellMoment
