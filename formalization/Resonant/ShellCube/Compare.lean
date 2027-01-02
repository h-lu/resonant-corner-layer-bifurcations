module
public import Resonant.ShellCube.Mode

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


lemma product (hd : Geometry d) (hu : ContinuousOn u d.closed)
    (hm : Mode d h w b φ) (ha : 0 ≤ a) (hs : SupLE d u a) :
    norm₂ d (u*φ) ≤ a := by
  have hc := classical_cont hm.1
  have hv := hu.mul hc
  rw [norm₂,Real.sqrt_le_iff]
  refine ⟨ha,?_⟩
  calc
    _ ≤ ∫ x in d.Ω, a^2 * (φ x * φ x) := by
      apply setIntegral_mono_on (Counting.int hd (hv.mul hv))
        ((Counting.int hd (hc.mul hc)).const_mul _) hd.isOpen.measurableSet
      intro x hx
      simp only [Pi.mul_apply]
      rw [mul_mul_mul_comm,← sq,← _root_.sq_abs]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _)
        (hs x (subset_closure hx)) _) (mul_self_nonneg _)
    _ = a^2 := by rw [integral_const_mul,show (∫ x in d.Ω, φ x * φ x) = 1 from hm.2.1,mul_one]

lemma cubic_sub (hd : Geometry d) (hu : ContinuousOn ψ d.closed) (hw : ContinuousOn φ d.closed) :
    cube d ψ - cube d φ = Pairing d (ψ-φ) (ψ*ψ) + Pairing d (ψ-φ) (ψ*φ) +
      Pairing d (ψ-φ) (φ*φ) := by
  have h₁ := Counting.int hd ((hu.sub hw).mul (hu.mul hu))
  have h₂ := Counting.int hd ((hu.sub hw).mul (hu.mul hw))
  have h₃ := Counting.int hd ((hu.sub hw).mul (hw.mul hw))
  rw [cube,cube,Pairing,Pairing,Pairing]
  erw [← integral_sub (Counting.int hd (hu.pow 3))
    (Counting.int hd (hw.pow 3)),← integral_add h₁ h₂,← integral_add (h₁.add h₂) h₃]
  apply integral_congr_ae
  filter_upwards with x
  simp only [Pi.mul_apply,Pi.sub_apply,Pi.pow_apply,Pi.add_apply]
  ring

lemma compare (hd : Geometry d) (hu : ContinuousOn ψ d.closed) (hw : ContinuousOn φ d.closed)
    (h₁ : norm₂ d (ψ*ψ) ≤ a) (h₂ : norm₂ d (ψ*φ) ≤ a)
    (h₃ : norm₂ d (φ*φ) ≤ b) (he : norm₂ d (ψ-φ) ≤ t) :
    |cube d ψ - cube d φ| ≤ t*(a+a+b) := by
  have ht := (show 0 ≤ norm₂ d (ψ-φ) from Real.sqrt_nonneg _).trans he
  rw [cubic_sub hd hu hw,mul_add,mul_add]
  exact (abs_add_le ..).trans (add_le_add
    ((abs_add_le ..).trans (add_le_add
      ((cauchy hd (hu.sub hw) (hu.mul hu)).trans (mul_le_mul he h₁ (Real.sqrt_nonneg _) ht))
      ((cauchy hd (hu.sub hw) (hu.mul hw)).trans (mul_le_mul he h₂ (Real.sqrt_nonneg _) ht))))
    ((cauchy hd (hu.sub hw) (hw.mul hw)).trans (mul_le_mul he h₃ (Real.sqrt_nonneg _) ht)))


end Corner.ShellCube
