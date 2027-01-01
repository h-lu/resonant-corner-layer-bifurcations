module
public import Resonant.Meridian.Space

@[expose] public noncomputable section
namespace Corner.Meridian
open Set Filter Topology MeasureTheory
open scoped ContDiff Classical ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 350000
variable {f g w u : Wave} {U V W : WaveJet} {M : Cylinder} {v : Normal}
  {a b c h z x t ε : ℝ} {s : ℂ} {i j k m n : ℕ} {p q : ℝ × ℝ}

variable {y y' w₀ : H}


lemma cyl_eq (hf : Integrable (Function.uncurry f) meridianMeasure) :
    cylInt f = (∫ p, f p.1 p.2 ∂meridianMeasure) / (period:ℂ) := by
  rw [cylInt,intervalIntegral.integral_of_le positive.le,← integral_Ico_eq_integral_Ioc]
  exact congrArg (· / (period:ℂ)) (integral_prod_symm (Function.uncurry f) hf).symm

def prod (f g : Wave) : Wave := fun z x => star (f z x) * g z x

lemma prod_inner (hf : Rep y f) (hg : Rep y' g) :
    (fun p => ⟪y p, y' p⟫_ℂ) =ᵐ[meridianMeasure] Function.uncurry (prod f g) := by
  filter_upwards [hf,hg] with p h₁ h₂
  rw [h₁,h₂,RCLike.inner_apply,mul_comm]
  rfl

lemma prod_int (hf : WaveL2 f) (hg : WaveL2 g) :
    Integrable (Function.uncurry (prod f g)) meridianMeasure :=
  (L2.integrable_inner (𝕜 := ℂ) (rep f) (rep g)).congr (prod_inner (read hf) (read hg))

lemma Rep.bracket_eq (hf : Rep y f) (hg : Rep y' g) :
    bracket f g = ⟪y,y'⟫_ℂ / (period:ℂ) := by
  change cylInt (prod f g) = _
  rw [cyl_eq (prod_int hf.mem hg.mem),L2.inner_def,integral_congr_ae (prod_inner hf hg)]
  rfl

lemma Rep.scalar (hf : Rep y f) (hg : Rep y' g) :
    ⟪y,y'⟫_ℂ = (period:ℂ)*bracket f g := by
  rw [hf.bracket_eq hg,mul_div_cancel₀ _ period_ne]

lemma Rep.norm_sq (hf : Rep y f) : ‖y‖^2 = period * waveNorm f ^ 2 := by
  have he := hf.scalar hf
  rw [inner_self_eq_norm_sq_to_K] at he
  change (‖y‖:ℂ)^2 = _ at he
  have ht := congrArg Complex.re he
  simp only [← Complex.ofReal_pow,Complex.ofReal_re,Complex.mul_re,Complex.ofReal_im,zero_mul,sub_zero] at ht
  have hp : 0 ≤ (bracket f f).re := nonneg_of_mul_nonneg_right (ht ▸ sq_nonneg ‖y‖) positive
  rw [waveNorm,Real.sq_sqrt hp]
  exact ht


end Corner.Meridian
