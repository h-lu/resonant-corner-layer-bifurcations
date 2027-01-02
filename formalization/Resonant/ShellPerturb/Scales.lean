module
public import Resonant.ShellPerturb.Powers

@[expose] public noncomputable section
namespace Corner.ShellPerturb
open Set Filter Topology Metric MeasureTheory
open scoped Classical ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 350000
open Physical Nonlinear Folds Reduce Locality
variable {N i j k l n m : ℕ} {d e : Data N} {B B' : Base N} {v : Normal}
  {a b c r s t ε δ μ h C M : ℝ} {φ ψ u w p q z : Field N} {F G R U : Family N}
  {x y : E N} {J : Finset ℕ}
open Shell ShellInvariant ShellLevels RadialGround SeedEstimate
variable {χ η f g : Line} {I : ℝ} {D : Built v (0 : Field N) R} {H : Built v (seed N k I χ) U}
  {hd : Geometry ((shell N).mean p)} {hN : 2 ≤ N}
open Angular Harmonic ShellRadial
variable {S : System N h (R h) f δ} {Y W : Field N}
variable {γ ρ τ ξ β : ℝ}


lemma windows (h₃ : 3 ≤ N) (hk : N+3 ≤ k) (hC : 0 < C)
    (ha : 0 < a) (hM : 0 < M) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ l : ℕ, 1 ≤ l → h*l ≤ M →
      Window N k l C h (a*h) (C/a*h^k) (separation N M*h^(k+3)) := by
  have hc := separation_pos h₃ hM
  filter_upwards [self_mem_nhdsWithin,NormalGap.tiny_mul zero_lt_one a,
    little (by decide : 1 < 3) one_pos ha,little (show 0 < k by omega)
      (div_pos hC ha) (show (0:ℝ)<1/16 by norm_num),
    little (show 1 < k+1 by omega) (show (0:ℝ)<2 by norm_num) (div_pos ha (by norm_num : (0:ℝ)<4)),
    little (show 1 < k+3 by omega) hc ha,entry_small hk hC hc ha]
    with h hp h₁ h₂ h₃' h₄ h₅ h₆ l hl hb
  change 0 < h at hp
  refine ⟨hl,by positivity,(mul_comm _ _).le.trans h₁,by simpa using h₂,?_,
    by simpa using h₃',?_,by positivity,by simpa using h₅,angular_scale h₃ hp hl hb k,h₆⟩
  · rw [pow_succ]
    exact le_of_eq (by field_simp)
  · rw [pow_one] at h₄
    linarith

lemma locate (hδ : 0 < δ) (a : ℝ) (hM : 0 < M) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ l : ℕ, 9*a ≤ h*l → ∀ u μ : ℝ, u ≤ 1/4 → u ≤ δ/4 →
      |μ-u| ≤ M*h^2 → Location N l δ h μ (a*h) := by
  filter_upwards [self_mem_nhdsWithin,NormalGap.tiny_mul (by norm_num : (0:ℝ)<1/4) a,
      NormalGap.tiny_mul (show 0 < δ/2 by positivity) (4*a),
      little (by decide : 0 < 2) hM (by norm_num : (0:ℝ)<1/4),
      little (by decide : 0 < 2) hM (show 0 < δ/4 by positivity)]
    with h hp h₁ h₂ h₃ h₄ l hl u μ hu hu' he
  change 0 < h at hp
  simp only [pow_zero,mul_one] at h₃ h₄
  exact ⟨by linarith [(abs_le.mp he).2],by linarith [(abs_le.mp he).2],
    by linarith only [mul_le_mul_of_nonneg_left hl hp.le]⟩



def width (a δ : ℝ) := min (a/2) (min (δ/4) (1/4))

lemma width_pos (ha : 0 < a) (hδ : 0 < δ) : 0 < width a δ := by
  unfold width
  exact lt_min (by positivity) (lt_min (by positivity) (by norm_num))

lemma eigen_bounds (hN : 2 ≤ N) (hl : N ≤ l) :
    (l:ℝ)^2 ≤ eigen N l ∧ eigen N l ≤ 2*(l:ℝ)^2 := by
  have hn : (2:ℝ) ≤ N := by exact_mod_cast hN
  have he : (N:ℝ) ≤ l := by exact_mod_cast hl
  rw [eigen]
  constructor <;> nlinarith

lemma scales (hN : 2 ≤ N) (hl : N ≤ l) (hh : 0 < h) (ha : 0 < a)
    (he : |h^2 * eigen N l-a| ≤ width a δ) :
    9*(Real.sqrt a/18) ≤ h*l ∧ h*l ≤ 2*Real.sqrt a := by
  have hb := abs_le.mp (he.trans (min_le_left ..))
  obtain ⟨h₁,h₂⟩ := eigen_bounds hN hl
  constructor
  · apply le_of_sq_le_sq _ (by positivity)
    nlinarith only [Real.sq_sqrt ha.le,hb.1,mul_le_mul_of_nonneg_left h₂ (sq_nonneg h)]
  apply le_of_sq_le_sq _ (by positivity)
  nlinarith only [Real.sq_sqrt ha.le,hb.2,mul_le_mul_of_nonneg_left h₁ (sq_nonneg h),ha]


end Corner.ShellPerturb
