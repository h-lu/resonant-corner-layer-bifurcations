module
public import Resonant.ShellCube.Error
public import Resonant.GauntCalc.Result

@[expose] public noncomputable section
namespace Corner.ShellCube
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

variable {L K : ℝ} {τ₀ : ℕ → ℝ → ℝ} {H₀ : ℕ → ℝ}
open ShellPerturb
variable {A₀ : ℝ} {y₀ z₀ w₀ : X B}
open ShellPolar


lemma pointwise (ha : 0 < a) (ht : 0 < t) :
    a*t^2 - a^3 ≤ t^3 := by
  rcases le_total t a with hh|hh
  · have hb := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le hh 2) ha.le
    linarith [pow_pos ht 3]
  linarith [mul_le_mul_of_nonneg_right hh (sq_nonneg t),pow_pos ha 3]

lemma radial_lower (N : ℕ) :
    ∃ c > 0, ∀ f : Line, ContinuousOn f band → (∀ r ∈ interiorR, 0 < f r) →
      radialInt N (f*f) = 1 → c ≤ radialInt N (f^3) := by
  let M := radialInt N 1
  let a := 1/(2*(|M|+1))
  have ha : 0 < a := by unfold a; positivity
  have hm : a*(|M|+1) = 1/2 := by unfold a; field_simp
  have hh : a*M ≤ 1/2 := by
    rw [← hm]
    exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)) ha.le
  have ha' : a ≤ 1 := by linarith [mul_nonneg ha.le (abs_nonneg M)]
  refine ⟨a/2,by positivity,fun f hf hp hu => ?_⟩
  have h₁ : ContinuousOn (a • (f*f)) band := continuousOn_const.mul (hf.mul hf)
  have h₂ : ContinuousOn (a^3 • (1 : Line)) band := continuousOn_const.mul continuousOn_const
  have ht := rad_mono N (h₁.sub h₂) (hf.pow 3) (fun r hr => by
    simpa only [Pi.sub_apply,Pi.mul_apply,Pi.smul_apply,smul_eq_mul,Pi.pow_apply,Pi.one_apply,mul_one,sq]
      using pointwise ha (hp _ hr))
  rw [rad_sub N h₁ h₂,rad_smul,rad_smul,hu,mul_one] at ht
  have hv : a^3 * M ≤ a/2 := by
    have he := mul_le_mul_of_nonneg_left hh (sq_nonneg a)
    nlinarith only [he,mul_le_of_le_one_right ha.le ha']
  exact le_trans (by linarith only [hv]) ht


end Corner.ShellCube
