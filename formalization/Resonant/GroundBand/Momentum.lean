module
public import Resonant.GroundBand.Remainder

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

def excess (v : Normal) (M : Cylinder) (h : ℝ) (u : graph S.A) :=
  energy (central S M h) u + v.a * Rayleigh.mass u - angularEnergy M h u

def expense (v : Normal) (S : Scale) := 2 + |v.a-S.d|

lemma excess_bound (v : Normal) (M : Cylinder) (h : ℝ) (u : graph S.A) :
    |excess v M h u| ≤ expense v S * Rungs.weight M h u := by
  have hw := weight_nn M h u
  have he := mass_weight M h u
  have ha := bounded_kinetic M h u
  have hf : 0 ≤ Rayleigh.mass u := sq_nonneg _
  have hl := mul_le_mul_of_nonneg_right (abs_le.mp (le_refl |v.a-S.d|)).1 hf
  have hr := mul_le_mul_of_nonneg_right (le_abs_self (v.a-S.d)) hf
  have ht := mul_le_mul_of_nonneg_left he (abs_nonneg (v.a-S.d))
  rw [excess,expense,abs_le]
  rw [Rungs.weight] at hw he ha ht ⊢
  constructor <;> linarith only [hw,ha.1,ha.2,hl,hr,ht]

lemma Split.excess_eq (H : Split S M h γ f w) (G : Ground v S γ) :
    excess v M h (f+w) = excess v M h w := by
  rw [excess,H.energy_add,H.mass_add,H.kinetic_add,first_energy G H.1,excess]
  ring

def normalError (v : Normal) (S : Scale) (γ C : ℝ) :=
  expense v S * factor C (margin S γ) * (2*Rungs.radius S γ)

def speedError (v : Normal) (S : Scale) (γ C : ℝ) :=
  normalError v S γ C + formError S γ C C + coefficient S γ C

namespace ModeAt
variable (H : ModeAt v S M h γ C a n m u)
include H

lemma normal_bound : |excess v M h u| ≤ normalError v S γ C * h^2 * Rayleigh.mass u := by
  obtain ⟨f,w,rfl,he,hf,hw⟩ := H.pieces
  have hp := factor_pos H.sharp.pos (margin_pos H.ground)
  rw [he.excess_eq H.ground]
  refine (excess_bound ..).trans ?_
  apply le_trans (mul_le_mul_of_nonneg_left (hw.trans (mul_le_mul_of_nonneg_left hf
    (mul_nonneg hp.le (sq_nonneg _)))) (show 0 ≤ expense v S by unfold expense; positivity))
  exact le_of_eq (by unfold normalError; ring)

lemma kinetic_bound :
    |angularEnergy M h u - (meridianK M h n)^2 * Rayleigh.mass u| ≤
      speedError v S γ C * h^2 * Rayleigh.mass u := by
  have h₁ := H.normal_bound
  have h₂ := H.small_form H.sharp
  have h₃ := H.eqn.full
  have h₄ := mul_le_mul_of_nonneg_right H.bound (show 0 ≤ Rayleigh.mass u from sq_nonneg _)
  rw [← abs_of_nonneg (show 0 ≤ Rayleigh.mass u from sq_nonneg _) ,← abs_mul,abs_le] at h₄
  rw [abs_of_nonneg (show 0 ≤ Rayleigh.mass u from sq_nonneg _),cell,bulk] at h₄
  rw [excess,abs_le] at h₁
  rw [abs_le] at h₂
  rw [speedError,abs_le]
  constructor <;> linarith only [h₁,h₂,h₃,h₄]
end ModeAt

end Corner.GroundBand
