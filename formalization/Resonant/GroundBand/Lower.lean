module
public import Resonant.GroundBand.Bounds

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

lemma lower_test (G : Ground v S γ) (R : Resolution P) (M : Cylinder) (h : ℝ)
    (n : ℕ) (σ : Bool) :
    ∃ u, u ≠ 0 ∧ energy P.T u ≤ R.val (modeIndex n σ - 1) * Rayleigh.mass u ∧
      ∀ q, symbol S M h q < min γ (bulk v M h n) → ⟪vector S.L q,J S.A u⟫_ℂ = 0 := by
  let W := initial R (modeIndex n σ - 1)
  cases n with
  | zero =>
    obtain ⟨u,hu,hz,_⟩ := avoid (S := S) (k := 0) Fin.elim0 (W := W)
      (by unfold W; rw [initial_rank]; omega)
    exact ⟨u,hz,initial_upper R hu,fun _ hq => False.elim (Nat.not_lt_zero _ (G.small hq).2)⟩
  | succ n =>
    obtain ⟨u,hu,hz,ho⟩ := avoid (S := S) (band n) (W := W)
      (by unfold W; rw [initial_rank]; exact Nat.lt_succ_of_le (lower_index n σ))
    refine ⟨u,hz,initial_upper R hu,fun q hq => ?_⟩
    obtain ⟨h₁,h₂⟩ := G.small hq
    obtain ⟨j,rfl⟩ := includes _ h₁ (Nat.lt_succ_iff.mp h₂)
    exact ho j

lemma Split.preserve (H : Split S M h γ f w)
    (ho : ∀ q, symbol S M h q < a → ⟪vector S.L q,J S.A (f+w)⟫_ℂ = 0) :
    a * Rayleigh.mass f ≤ energy (central S M h) f := by
  apply lower_bound
  intro q hq
  rcases H.2.1 q with he|he
  · exact he
  simpa only [map_add,inner_add_right,he,add_zero] using ho q hq

namespace Comparison
variable (H : Comparison v S M h γ C)
include H

lemma lower (ho : Rayleigh.Ordered (operator S M h m) (modeIndex n σ - 1) a)
    (hβ : bulk v M h n ≤ γ/2) :
    cell v M h n m - loss C (margin S γ) * Rungs.radius S γ * h^2 ≤ a := by
  obtain ⟨P,R,hT,rfl⟩ := ho
  obtain ⟨u,hz,ht,hu⟩ := lower_test H.ground R M h n σ
  obtain ⟨f,w,rfl,he⟩ := GroundBand.split H.ground H.valid u
  have hf := he.preserve hu
  rw [min_eq_right (hβ.trans (half_le_self H.ground.pos.le))] at hf
  have hw : bulk v M h n * Rayleigh.mass w ≤ 3 * energy (central S M h) w / 4 := by
    have hmw : 0 ≤ Rayleigh.mass w := sq_nonneg _
    linarith only [he.2.2,mul_le_mul_of_nonneg_right hβ hmw,
      mul_nonneg H.ground.pos.le hmw]
  have h₁ := (abs_le.mp (H.reserve he)).1
  rw [← hT,← endpoint,along,one_mul,he.energy_add] at ht
  have hl := loss_pos H.sharp.pos (margin_pos H.ground)
  have hb : (bulk v M h n + S.d) * Rayleigh.mass f ≤
      Rungs.radius S γ * Rayleigh.mass (f+w) := by
    rw [he.mass_add,mul_add]
    apply le_add_of_le_of_nonneg
    · exact mul_le_mul_of_nonneg_right (by rw [Rungs.radius]; linarith [le_abs_self S.d,
        H.ground.pos]) (sq_nonneg _)
    exact mul_nonneg (radius_pos H.ground).le (sq_nonneg _)
  have h₂ := mul_le_mul_of_nonneg_left hb (mul_nonneg hl.le (sq_nonneg h))
  have h₃ := mul_le_mul_of_nonneg_left hf (sub_nonneg.mpr H.narrow)
  rw [Rungs.weight] at h₁
  apply le_of_mul_le_mul_right _ (mass_pos hz)
  rw [cell]
  rw [he.mass_add] at h₂ ht ⊢
  linarith only [ht,h₁,h₂,h₃,hw]

theorem estimate (ho : Rayleigh.Ordered (operator S M h m) (modeIndex n σ - 1) a)
    (hβ : bulk v M h n ≤ γ/2) :
    |a - cell v M h n m| ≤ loss C (margin S γ) * Rungs.radius S γ * h^2 := by
  rw [abs_le]
  exact ⟨by linarith only [H.lower ho hβ],by linarith only [H.upper ho hβ]⟩

end Comparison

end Corner.GroundBand
