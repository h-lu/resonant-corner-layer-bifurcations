module
public import Resonant.Orientation.Reflected

@[expose] public noncomputable section
namespace Corner.Orientation
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Quartic Doublet
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {S : Scale} {P : Problem S} {R : Resolution P}
  {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling} {p : PhaseFamily}
  {k i j n m : ℕ} {a b c h s t C K r ε : ℝ} {σ τ : Bool}
  {u w f g e d ξ ζ : Wave} {α β γ μ : ℂ} {Y Z : H}
  {d₁ : Data 2} {D : Set (E 2)}
open Compass
variable {δ ρ : ℝ}


lemma to_axis (hρ : 1/8 ≤ ρ) (hb : β = (‖β‖:ℂ))
    (ha : ‖α * (ρ:ℂ) - β‖ ≤ δ) :
    ‖α - (‖α‖:ℂ)‖ ≤ 16 * δ := by
  have hr : 0 ≤ ρ := by linarith
  have h₁ : ‖β - (‖α‖:ℂ) * ρ‖ ≤ δ := by
    have he := (abs_norm_sub_norm_le (α*(ρ:ℂ)) β).trans ha
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hr,abs_sub_comm] at he
    calc
      _ = ‖(‖β‖:ℂ) - ‖α‖ * (ρ:ℂ)‖ := congrArg (fun b : ℂ => ‖b - (‖α‖:ℂ) * ρ‖) hb
      _ ≤ _ := by rw [← Complex.ofReal_mul,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
                  exact he
  have h₂ := (norm_sub_le_norm_sub_add_norm_sub (α*(ρ:ℂ)) β ((‖α‖:ℂ)*ρ)).trans (add_le_add ha h₁)
  rw [← sub_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg hr] at h₂
  linarith [mul_le_mul_of_nonneg_left hρ (norm_nonneg (α - (‖α‖:ℂ)))]

lemma phase_error (E : Quartic.Duo u (star u)) (hf : rapidWave f)
    (hξ : rapidWave ξ) (hn : waveNorm ξ = 1) (ho : Oriented ξ u)
    (hρ : 1/8 ≤ ‖bracket ξ u‖) (hb : bracket ξ f = (‖bracket ξ f‖:ℂ))
    (ha : waveNorm (f - α • u) ≤ δ) (he : |waveNorm f - 1| ≤ ε) :
    ‖α - 1‖ ≤ 17*δ + ε := by
  have h₁ := Quartic.norm_bound hξ (sub_rapid hf (smul_rapid E.fst α))
  rw [bracket_sub hξ hf (smul_rapid E.fst α),bracket_mul hξ E.fst,ho.1,hn,one_mul,norm_sub_rev] at h₁
  have h₂ := to_axis hρ hb (h₁.trans ha)
  have h₃ := (wave_le hf (smul_rapid E.fst α)).trans ha
  rw [Trial.wave_smul E.fst,unit_norm E.fst E.left_norm,mul_one] at h₃
  have h₄ : ‖(‖α‖:ℂ) - 1‖ ≤ δ + ε := by
    rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact (abs_sub_le _ (waveNorm f) _).trans (add_le_add (by rwa [abs_sub_comm]) he)
  linarith [norm_sub_le_norm_sub_add_norm_sub α (‖α‖:ℂ) 1]


end Corner.Orientation
