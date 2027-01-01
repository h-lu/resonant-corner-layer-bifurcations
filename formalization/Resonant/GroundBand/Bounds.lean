module
public import Resonant.GroundBand.Forms

@[expose] public noncomputable section
namespace Corner.GroundBand
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip Rayleigh Rungs
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {a b h t x z r s c C ρ ε δ γ η d A D B : ℝ} {S : Scale} {i j : Axis} {l k m n N : ℕ}
  {q p : Meridian.Index} {σ : Bool} {u w y f g : graph S.A} {T U : Op S}
  {W : Submodule ℂ (graph S.A)} {P : Problem S}

lemma Compressed.bound (H : Compressed M h T C) (he : 0 < η)
    (hf : f ∈ first S) (w : graph S.A) (hw : |energy T w| ≤ δ * Rungs.weight M h w) :
    |energy T (f+w)| ≤ loss C η * h^2 * Rungs.weight M h f + (δ+η) * Rungs.weight M h w := by
  rw [expand H.symm,loss]
  have hb := H.young he hf w
  have hu := (abs_add_le (energy T f + energy T w) (2 * cross T w f)).trans
    (add_le_add (abs_add_le ..) le_rfl)
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)] at hu
  linarith only [hu,hb,H.compressed f hf,hw]

structure Comparison (v : Normal) (S : Scale) (M : Cylinder) (h γ C : ℝ) : Prop where
  ground : Ground v S γ
  valid : Valid M h
  small : Relative S M h (margin S γ)
  sharp : Compressed M h (patch S M h) C
  narrow : loss C (margin S γ) * h^2 ≤ 1

namespace Comparison
variable (H : Comparison v S M h γ C)
include H

lemma window (hl : ∀ n m s, COrdered v M h m (modeIndex n s) (L h n m s))
    (hb : betaZero v M = 0) : Window v S M L γ h (margin S γ) := by
  have hr := radius_pos H.ground
  refine ⟨H.ground,H.valid,H.small,(margin_le H.ground).trans (by norm_num),?_,?_,hl⟩
  · unfold margin
    field_simp
    exact le_rfl
  simp [hb,avg]
  exact div_nonneg H.ground.pos.le (by norm_num)

lemma reserve (he : Split S M h γ f w) :
    |energy (patch S M h) (f+w)| ≤
      loss C (margin S γ) * h^2 * Rungs.weight M h f + energy (central S M h) w / 4 := by
  apply (H.sharp.bound (margin_pos H.ground) he.1 w (H.small.diag w)).trans
  linarith only [he.reserve H.ground]

lemma upper (ho : Rayleigh.Ordered (operator S M h m) (modeIndex n σ - 1) a)
    (hβ : bulk v M h n ≤ γ/2) :
    a ≤ cell v M h n m + loss C (margin S γ) * Rungs.radius S γ * h^2 := by
  obtain ⟨P,R,hT,rfl⟩ := ho
  obtain ⟨u,hu,hz,h₀⟩ := exists_lower R (n := modeIndex n σ - 1) (W := spanAt S (band n))
    (by rw [Rungs.dim (distinct n)]; exact upper_index n σ)
  have hd : energy (central S M h) u ≤ bulk v M h n * Rayleigh.mass u := by
    apply span_upper _ hu
    intro i
    rw [H.ground.level (q := band n i) rfl]
    exact bulk_mono _ _ _ (Rungs.bounded i)
  have hs := mass_pos hz
  have hb : Rungs.weight M h u ≤ Rungs.radius S γ * Rayleigh.mass u := by
    rw [Rungs.weight,Rungs.radius]
    linarith only [hd,mul_le_mul_of_nonneg_right (show bulk v M h n + S.d ≤ γ + |S.d| from
      by linarith [le_abs_self S.d,H.ground.pos]) hs.le]
  have hm := margin_pos H.ground
  have hl := (H.sharp.compressed u (span hu)).trans (mul_le_mul_of_nonneg_left hb
    (mul_nonneg H.sharp.pos.le (sq_nonneg _)))
  rw [← hT,← endpoint,along,one_mul] at h₀
  apply le_of_mul_le_mul_right _ hs
  have hc := (le_abs_self _).trans hl
  unfold loss
  have he : C ≤ C + C^2 / margin S γ := le_add_of_nonneg_right (by positivity)
  rw [cell]
  linarith only [hd,h₀,hc,mul_le_mul_of_nonneg_right he
    (show 0 ≤ h^2 * (Rungs.radius S γ * Rayleigh.mass u) from
      mul_nonneg (sq_nonneg h) (mul_nonneg (radius_pos H.ground).le hs.le))]

end Comparison

end Corner.GroundBand
