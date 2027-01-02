module
public import Resonant.Ripple.Trial

@[expose] public noncomputable section
namespace Corner.Ripple
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {S : Scale} {M : Cylinder} {v : Normal} {L : Levels}
  {u w f g : Wave} {y y' : H} {r s : graph S.A} {a h t b c C : ℝ}
  {i j : Axis} {p : Plane} {z x : ℝ} {G : Axis → Wave} {α β : ℂ}
open Carrier
variable {ι : Type} {F G₀ : ι → Wave} {d e : ι → ℂ} {l : ℝ → ℂ}
variable {q : Window v M} {U V : ℝ → Line} {m : ℕ}
open Envelope
variable {A₀ B₀ : Window v M → Wave}


lemma stable_pair {u₁ u₂ w₁ w₂ : H}
    (h₁ : ‖w₁‖ = Real.sqrt period) (h₂ : ‖w₂‖ = Real.sqrt period)
    (he : ‖⟪w₁,w₂⟫_ℂ‖ ≤ period/32) (hu : ‖u₁-w₁‖ ≤ Real.sqrt period / 32)
    (hw : ‖u₂-w₂‖ ≤ Real.sqrt period / 32) :
    period/2 ≤ ‖u₁‖^2 ∧ period/2 ≤ ‖u₂‖^2 ∧ ‖⟪u₁,u₂⟫_ℂ‖ ≤ period/2/4 := by
  have h₀ := Real.sqrt_pos.mpr Meridian.positive
  have hs := Real.sq_sqrt Meridian.positive.le
  have bound (u w : H) (h : ‖w‖ = Real.sqrt period) (hd : ‖u-w‖ ≤ Real.sqrt period/32) :
      period/2 ≤ ‖u‖^2 ∧ ‖u‖ ≤ 2*Real.sqrt period := by
    have hh := abs_le.mp ((abs_norm_sub_norm_le u w).trans hd)
    have hg : 3/4 * Real.sqrt period ≤ ‖u‖ := by linarith
    exact ⟨by nlinarith [pow_le_pow_left₀ (by positivity) hg 2],by linarith⟩
  obtain ⟨h₃,h₄⟩ := bound u₁ w₁ h₁ hu
  refine ⟨h₃,(bound u₂ w₂ h₂ hw).1,?_⟩
  have haa := (norm_inner_le_norm (𝕜 := ℂ) u₁ (u₂-w₂)).trans
    (mul_le_mul h₄ hw (norm_nonneg _) (by positivity))
  have hab := (norm_inner_le_norm (𝕜 := ℂ) (u₁-w₁) w₂).trans
    (mul_le_mul hu h₂.le (norm_nonneg _) (by positivity))
  have eq : ⟪u₁,u₂⟫_ℂ = ⟪u₁,u₂-w₂⟫_ℂ + (⟪u₁-w₁,w₂⟫_ℂ + ⟪w₁,w₂⟫_ℂ) := by
    rw [inner_sub_right,inner_sub_left,sub_add_cancel,sub_add_cancel]
  rw [eq]
  exact (norm_add_le ..).trans ((add_le_add haa ((norm_add_le ..).trans (add_le_add hab he))).trans
    (by linarith only [hs]))

lemma independent (S : Scale) (hf : rapidWave f) (hg : rapidWave g) (hh : bracket f f = 1)
    (hx : ‖bracket f (star f)‖ ≤ 1/32) (he : Flux.Major (g-f) c)
    (hc : c * Flux.baseSize ≤ Real.sqrt period/32) :
    Duo.Independent (Meridian.lift S hg) (Meridian.lift S (star_rapid hg)) (period/2) := by
  have h₁ := read (Meridian.mem hf)
  have h₂ := read (Meridian.mem (star_rapid hf))
  have hv : ‖⟪rep f,rep (star f)⟫_ℂ‖ ≤ period/32 := by
    rw [h₁.scalar h₂,norm_mul,Complex.norm_real,Real.norm_of_nonneg Meridian.positive.le]
    exact (mul_le_mul_of_nonneg_left hx Meridian.positive.le).trans_eq (by ring)
  have h₃ := read (Meridian.mem hg)
  have h₄ := read (Meridian.mem (star_rapid hg))
  have he' := he.star
  rw [star_sub] at he'
  have hi := stable_pair (h₁.normal_iff.mp hh)
    (h₂.normal_iff.mp (by rw [Packets.bracket_star,hh,map_one])) hv
    ((he.bound (h₃.sub h₁)).trans hc) ((he'.bound (h₄.sub h₂)).trans hc)
  exact ⟨hi.1,hi.2.1,hi.2.2⟩


end Corner.Ripple
