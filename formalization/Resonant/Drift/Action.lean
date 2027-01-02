module
public import Resonant.Complement.Result

@[expose] public noncomputable section
namespace Corner.Drift
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 460000
open Physical Nonlinear Folds Reduce RankOne Directional Control
variable {N : ℕ} {d : Data N} {D K : Set (E N)} {v : Normal} {U V V₀ : Family N}
  {x y z : E N} {ψ f g φ : Field N} {χ η w : Line} {a b c r s t h C ε : ℝ}
  {H l : ℕ → ℝ} {Ψ : ℕ → Field N} {L γ ρ d₀ J₂ : ℝ}
  {p : Pulses N} {i k n j : ℕ} {m : ℤ}
  {W Y B₀ : Coeff N} {F G Z₀ : E N → Line} 
  {A₀ W₀ : Past N} {Y₀ : Set (Field N)} {p₀ T₀ pwr : ℝ}
  {Ξ : ℕ → Controls → ScalarChart N} {u : Field N} {r₀ r₁ : Controls}
  {B : Base N} {u₀ v₀ w₀ a₀ b₀ z₀ : X B} {Φ : RealChart N}
  {T : Outside.Collar B.d} {M : Annulus.Frame B.d D ρ}
open Isolate Corner.Complement
variable {Z₁ V₁ : ℝ → X B} {μ : Line} {f₀ g₀ : X B}

def ratio (t : ℝ) := Real.exp t ^ 2

lemma ratio_zero : ratio 0 = 1 := by simp [ratio]

def Frame (h : ℝ) (Z₁ V₁ : ℝ → X B) (μ : Line) :=
  ∀ᶠ t in 𝓝 (0:ℝ), Crossing.Fixed (((timeH h t)^2)⁻¹ • Z₁ t)
    (μ t/(timeH h t)^2) (V₁ t)

lemma move_source (hh : 0 < h) (t : ℝ)
    (hu : Forced ((h^2)⁻¹ • u₀) v₀ ((h^2)⁻¹ • g₀)) (w₀ : X B) :
    Forced (((timeH h t)^2)⁻¹ • w₀) v₀
      (((timeH h t)^2)⁻¹ • (ratio t • g₀ + (w₀ - ratio t • u₀)*v₀)) := by
  have he : ((timeH h t)^2)⁻¹ * ratio t = (h^2)⁻¹ := by
    unfold ratio timeH
    rw [mul_pow,mul_inv_rev]
    field_simp
  rw [smul_add,smul_smul,he,← smul_mul_assoc,smul_sub,smul_smul,he]
  exact hu.change _

lemma Frame.test (ha : Frame (B := B) h Z₁ V₁ μ) (hh : 0 < h)
    (hu : Forced ((h^2)⁻¹ • Z₁ 0) u₀ ((h^2)⁻¹ • g₀)) :
    (fun t => pair B (V₁ t) (ratio t • g₀ + (Z₁ t - ratio t • Z₁ 0)*u₀)) =ᶠ[𝓝 (0:ℝ)]
      fun t => μ t * pair B (V₁ t) u₀ := by
  filter_upwards [ha] with t ht
  have he := forced_inner ht (move_source hh t hu (Z₁ t))
  rw [map_smul,smul_eq_mul,div_eq_inv_mul,mul_assoc] at he
  have hp : 0 < timeH h t := mul_pos hh (Real.exp_pos _)
  exact mul_left_cancel₀ (by positivity : ((timeH h t)^2)⁻¹ ≠ 0) he

lemma Frame.derivative (ha : Frame (B := B) h Z₁ V₁ μ) (hh : 0 < h)
    (hu : Forced ((h^2)⁻¹ • Z₁ 0) u₀ ((h^2)⁻¹ • g₀))
    (hv : DifferentiableAt ℝ V₁ 0) (hz : DifferentiableAt ℝ Z₁ 0)
    (hb : DifferentiableAt ℝ μ 0) :
    pair B (deriv V₁ 0) g₀ + 2 * pair B (V₁ 0) g₀ +
        pair B (V₁ 0) ((deriv Z₁ 0 - (2:ℝ) • Z₁ 0)*u₀) =
      deriv μ 0 * pair B (V₁ 0) u₀ + μ 0 * pair B (deriv V₁ 0) u₀ := by
  have hr : HasDerivAt ratio 2 0 := by
    change HasDerivAt (Real.exp ^ 2) 2 0
    simpa only [Nat.cast_ofNat,Nat.reduceSub,pow_one,Real.exp_zero,mul_one] using
      (Real.hasDerivAt_exp 0).pow 2
  have ht := (hr.smul_const g₀).add ((hz.hasDerivAt.sub (hr.smul_const (Z₁ 0))).mul_const u₀)
  have h₁ := PulsePrep.general_product (pair B) hv.hasDerivAt ht
  have h₂ := hb.hasDerivAt.mul (PulsePrep.general_product (pair B) hv.hasDerivAt (hasDerivAt_const 0 u₀))
  have he := (h₁.congr_of_eventuallyEq (ha.test hh hu).symm).unique h₂
  simp only [Pi.add_apply,Pi.sub_apply,ratio_zero,one_smul,sub_self,
    zero_mul,add_zero,map_zero,map_add,map_smul,smul_eq_mul] at he
  linarith only [he]



lemma Frame.speed (ha : Frame (B := B) h Z₁ V₁ μ) (hh : 0 < h)
    (hn : pair B (V₁ 0) (V₁ 0) = 1) (hv : DifferentiableAt ℝ V₁ 0)
    (hz : DifferentiableAt ℝ Z₁ 0) (hb : DifferentiableAt ℝ μ 0) :
    deriv μ 0 = 2 * μ 0 + pair B (V₁ 0) ((deriv Z₁ 0 - (2:ℝ) • Z₁ 0) * V₁ 0) := by
  have hu : Forced ((h^2)⁻¹ • Z₁ 0) (V₁ 0) ((h^2)⁻¹ • μ 0 • V₁ 0) := by
    have he := ha.self_of_nhds
    rw [smul_smul,← div_eq_inv_mul]
    simpa only [timeH,Real.exp_zero,mul_one,Crossing.Fixed,Forced] using he
  have he := ha.derivative hh hu hv hz hb
  simp only [map_smul,smul_eq_mul,hn,mul_one] at he
  linarith only [he]


end Corner.Drift
