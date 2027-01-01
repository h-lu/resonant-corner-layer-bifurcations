module
public import Resonant.Orientation.Triangle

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


lemma flipped (hf : rapidWave f) (hu : rapidWave u) :
    bracket (star f) u = bracket (star u) f := by
  rw [← bracket_conj hu (star_rapid hf),← Packets.bracket_star,star_star]

lemma product (E : Quartic.Duo u (star u)) (hf : rapidWave f) :
    2*‖bracket u f‖*‖bracket (star u) f‖ ≤
    ‖bracket (star f) f‖ + waveNorm f * waveNorm (Quartic.project u (star u) f) := by
  have hs := star_rapid hf
  have hb := Quartic.norm_bound hs (E.project hf).1
  rw [Packets.waveNorm_star] at hb
  have he : (2:ℂ)*bracket u f*bracket (star u) f =
      bracket (star f) f - bracket (star f) (Quartic.project u (star u) f) := by
    rw [Quartic.project,bracket_sub hs hf (add_rapid (smul_rapid E.fst _) (smul_rapid E.snd _)),
      bracket_add hs (smul_rapid E.fst _) (smul_rapid E.snd _),
      bracket_mul hs E.fst,bracket_mul hs E.snd,flipped hf E.fst,flipped hf E.snd,star_star]
    ring
  have ht := (norm_sub_le (bracket (star f) f) _).trans (add_le_add_right hb _)
  rw [← he,norm_mul,norm_mul,Complex.norm_ofNat] at ht
  exact ht

lemma minority (E : Quartic.Duo u (star u)) (hf : rapidWave f)
    (ha : 1/4 ≤ ‖bracket u f‖) (hn : waveNorm f ≤ 2)
    (hm : ‖bracket (star f) f‖ ≤ ε) (hp : waveNorm (Quartic.project u (star u) f) ≤ ε) :
    waveNorm (f - bracket u f • u) ≤ 7*ε := by
  have hb : ‖bracket (star u) f‖ ≤ 6*ε := by
    have h₁ := mul_le_mul_of_nonneg_right ha (norm_nonneg (bracket (star u) f))
    have h₂ := mul_le_mul hn hp (wave_nonneg _) (by norm_num)
    linarith [product E hf]
  have ht := Trial.wave_add (E.project hf).1 (smul_rapid E.snd (bracket (star u) f))
  rw [show Quartic.project u (star u) f + bracket (star u) f • star u = f - bracket u f • u
    by unfold Quartic.project; abel,Trial.wave_smul E.snd,unit_norm E.snd E.right_norm] at ht
  linarith


end Corner.Orientation
