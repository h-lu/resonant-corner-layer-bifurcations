module
public import Resonant.ShellCube.Radial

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


lemma recover (hN : 2 ≤ N) (hy : Zonal N l Y) (hz : LowestRadial R h Y z) :
    ∃ f, ContinuousOn f band ∧ (∀ r ∈ interiorR, 0 < f r) ∧ radialInt N (f*f) = 1 ∧
      cube (shell N) z = radialInt N (f^3) * avg (fun x => (Y x)^3) := by
  obtain ⟨⟨f,hp,hf⟩,b,hb,_⟩ := hz
  have ht := classical_cont hb.1
  have hr : ContinuousOn f band := by
    have h₁ := Harmonic.pole_mem (N := N) (by omega)
    refine ((north_cont (N := N) (by omega) ht).div_const (Y (pole N))).congr ?_
    intro r h
    change f r = z (r • pole N)/Y (pole N)
    rw [hf (scale_closed h₁ h),lift_scale h₁ h,mul_div_cancel_right₀ _ hy.2.2.2.1.ne']
  refine ⟨f,hr,hp,?_,?_⟩
  · have hn := hb.2.1
    rw [pair_congr (geometry hN) hf hf,lift_pair hN hr hr hy.1.continuous.continuousOn
      hy.1.continuous.continuousOn,(zonal_unit hy).normalized,mul_one] at hn
    exact hn
  apply separate hN (ht.pow 3) (f^3) (fun x => (Y x)^3)
  intro y hY t hh
  have he := inner_band (shifted hh)
  rw [Pi.pow_apply,hf (scale_closed hY he),lift_scale hY he,mul_pow,Pi.pow_apply]

lemma lower (h₃ : 3 ≤ N) :
    ∃ c > 0, ∀ l : ℕ, 1 ≤ l → Even l → ∀ Y, Zonal N l Y → ∀ (R : Family N) h z,
      LowestRadial R h Y z → c/(l:ℝ)^N ≤ cube (shell N) z := by
  obtain ⟨c,hc,he⟩ := radial_lower N
  have hm := mass_pos (N := N) (by omega)
  refine ⟨c * (Real.sqrt (mass N)*2^N)⁻¹,by positivity,fun l hl hE Y hY R h z hz => ?_⟩
  obtain ⟨f,hf,hp,hu,hz'⟩ := recover (by omega) hY hz
  rw [hz',zonal_unique h₃ hY (zonal h₃ l),div_eq_mul_inv,mul_assoc]
  obtain ⟨i,rfl⟩ := hE
  exact mul_le_mul (he f hf hp hu) (GauntCalc.normalized_lower h₃ (pole_mem (by omega))
    (by omega)) (by positivity) (hc.le.trans (he _ hf hp hu))


end Corner.ShellCube
