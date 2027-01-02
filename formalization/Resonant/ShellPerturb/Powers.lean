module
public import Resonant.ShellPerturb.Isolate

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


lemma little (hm : n < m) (hC : 0 < C) (ha : 0 < a) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), C*h^m ≤ a*h^n := by
  filter_upwards [RefBuild.small,NormalGap.tiny_mul ha C] with h hh ht
  calc
    _ ≤ C*h^(n+1) := mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hh.1.le hh.2.le hm) hC.le
    _ = h*C*h^n := by rw [pow_succ]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right ht (pow_nonneg hh.1.le _)

lemma entry_small (hk : N+3 ≤ k) (hC : 0 < C) (hc : 0 < c) (ha : 0 < a) :
    ∀ᶠ h in 𝓝[>] (0:ℝ),
      6*(C*h^(k+1))*(C/a*h^k) + C*h^(2*k+2) ≤ c*h^(k+3)*h^N/128 := by
  filter_upwards [little (show k+3+N < k+1+k by omega) (show 0 < 6*C*(C/a) by positivity)
      (show 0 < c/256 by positivity),little (show k+3+N < 2*k+2 by omega) hC
      (show 0 < c/256 by positivity)] with h he hf
  rw [pow_add h (k+1),pow_add h (k+3)] at he
  rw [pow_add h (k+3)] at hf
  linarith only [he,hf]

def separation (N : ℕ) (M : ℝ) := gapConstant N / (4*M^2)

lemma separation_pos (h₃ : 3 ≤ N) (hM : 0 < M) : 0 < separation N M :=
  div_pos (gapConstant_pos h₃) (by positivity)

lemma angular_scale (h₃ : 3 ≤ N) (hh : 0 < h) (hl : 1 ≤ l) (hb : h*l ≤ M) (k : ℕ) :
    separation N M * h^(k+3) ≤ h^(k+1)/4 * (gapConstant N/(l:ℝ)^2) := by
  have ht : 0 < (l:ℝ) := by exact_mod_cast (show 0 < l by omega)
  have hm : 0 < M := lt_of_lt_of_le (by positivity) hb
  have he := pow_le_pow_left₀ (by positivity) hb 2
  have hg := gapConstant_pos h₃
  rw [separation,show h^(k+3) = h^(k+1)*h^2 from pow_add h (k+1) 2]
  rw [mul_pow] at he
  field_simp
  exact he


end Corner.ShellPerturb
