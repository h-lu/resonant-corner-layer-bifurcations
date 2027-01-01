module
public import Resonant.SmallEnergy.Setting

@[expose] public noncomputable section
namespace Corner.SmallEnergy
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip Rayleigh Rungs
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {a b h t x z r s c C ρ ε δ γ η d₀ A D B : ℝ} {S : Scale} {i j : Axis} {l k m n N : ℕ}
  {q p : Meridian.Index} {σ : Bool} {u w y f g : graph S.A} {T : Op S}
  {W : Submodule ℂ (graph S.A)} {P : Problem S}
open GroundBand
open SmallBand
open Carrier (Circular)
variable {U V : Wave} {F G : Line} {d d₁ d₂ : ℝ → ℂ} {e e₁ e₂ : Meridian.H}
open GroundSlice

def budget (S : Scale) (γ C D : ℝ) :=
  1 + D + loss C (margin S γ) * limitWeight S

lemma budget_pos (G : Ground v S γ) (hc : 0 < C) (hd : 0 < D) : 0 < budget S γ C D :=
  add_pos (add_pos one_pos hd) (mul_pos (loss_pos hc (margin_pos G)) (limit_pos S))

namespace State
variable (H : State v S M h m γ C D f w)
include H

lemma patch_lower :
    -(loss C (margin S γ) * limitWeight S * h^2) -
      2 * margin S γ * Rungs.weight M h w ≤ energy (patch S M h) (f+w) := by
  have hp := margin_pos H.ground
  have ha := (abs_le.mp (H.bottom.compressed H.sharp)).1
  have hb := (abs_le.mp (H.small.diag w)).1
  have hc := H.bottom.young H.sharp hp w
  have hd := mul_le_mul_of_nonneg_left H.ground_le
    (mul_nonneg (loss_pos H.sharp.pos hp).le (sq_nonneg h))
  rw [expand H.sharp.symm]
  rw [loss] at hd ⊢
  linarith only [ha,hb,hc,hd,neg_le_abs (cross (patch S M h) w f)]

theorem control :
    angularEnergy M h f + 6 * margin S γ * Rungs.weight M h w ≤ budget S γ C D * h^2 := by
  have he := H.energy_le
  rw [← endpoint,along,one_mul,expand (symmetric_central _ _ _),
    H.bottom.central_zero H.rest H.ground,H.bottom.energy_eq H.ground,
    H.bottom.mass_add H.rest H.ground M] at he
  have hd := mul_le_mul_of_nonneg_right (abs_le.mp H.detune).2
    (show 0 ≤ Rayleigh.mass f from sq_nonneg _)
  have hb := mul_le_mul_of_nonneg_left H.mass_le (mul_nonneg H.size.le (sq_nonneg h))
  rw [SmallBand.offset] at hd
  rw [budget]
  linarith only [he,H.hp,H.patch_lower,H.rest.reserve H.ground M h,hd,hb,
    mul_nonneg (sq_nonneg (h*m)) (show 0 ≤ Rayleigh.mass w from sq_nonneg _)]

lemma first :
    angularEnergy M h f ≤ budget S γ C D * h^2 := by
  apply le_trans _ H.control
  exact le_add_of_nonneg_right (mul_nonneg
    (mul_nonneg (by norm_num) (margin_pos H.ground).le) (weight_nn ..))

lemma remainder :
    Rungs.weight M h w ≤ budget S γ C D / (6 * margin S γ) * h^2 := by
  rw [div_mul_eq_mul_div,le_div_iff₀ (mul_pos (by norm_num) (margin_pos H.ground)),mul_comm]
  exact le_trans (le_add_of_nonneg_left (bounded_kinetic M h f).1) H.control

lemma angular :
    ‖X S.A f‖ ≤ D * Real.sqrt (budget S γ C D) := by
  have hb := budget_pos H.ground H.sharp.pos H.size
  have ha : M.ρ * ‖X S.A f‖ ≤ Real.sqrt (budget S γ C D) := by
    apply Real.le_sqrt_of_sq_le
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos H.hpos)
    rw [show (M.ρ * ‖X S.A f‖)^2 * h^2 = angularEnergy M h f by unfold angularEnergy; ring]
    exact H.first
  calc
    _ ≤ M.ρ⁻¹ * Real.sqrt (budget S γ C D) := (le_inv_mul_iff₀ H.valid.rho).mpr ha
    _ ≤ _ := mul_le_mul_of_nonneg_right H.inverse (Real.sqrt_nonneg _)

end State

end Corner.SmallEnergy
