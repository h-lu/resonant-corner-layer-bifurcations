module
public import Resonant.GroundSlice.Weak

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

structure Close (v : Normal) (S : Scale) (M : Cylinder) (h : ℝ) (m : ℕ)
    (γ C D : ℝ) : Prop extends GroundBand.Comparison v S M h γ C where
  upper : h ≤ 1
  size : 0 < D
  inverse : M.ρ⁻¹ ≤ D
  length : M.ρ ≤ D
  detune : |SmallBand.offset v h m| ≤ D*h^2

structure State (v : Normal) (S : Scale) (M : Cylinder) (h : ℝ) (m : ℕ)
    (γ C D : ℝ) (f w : graph S.A) : Prop extends Close v S M h m γ C D where
  bottom : Bottom f
  rest : Rest w
  quasi : Quasi S M h m (f+w)

def limitWeight (S : Scale) := 2 * (1+|S.d|)

lemma limit_pos (S : Scale) : 0 < limitWeight S := by unfold limitWeight; positivity

namespace State
variable (H : State v S M h m γ C D f w)
include H

lemma hpos : 0 < h := H.valid.hp

lemma hp : h^3 ≤ h^2 := by linarith only [mul_le_mul_of_nonneg_right H.upper (sq_nonneg h)]

lemma unit : Rayleigh.mass (f+w) = 1 := by rw [Rayleigh.mass,H.quasi.unit,one_pow]

lemma mass : Rayleigh.mass f + Rayleigh.mass w = 1 :=
  (H.bottom.mass_add H.rest H.ground M).symm.trans H.unit

lemma mass_le : Rayleigh.mass f ≤ 1 := by
  exact le_trans (le_add_of_nonneg_right (sq_nonneg _)) H.mass.le

lemma energy_le : energy (operator S M h m) (f+w) ≤ h^3 := by
  have he := H.quasi.test (f+w)
  rw [H.quasi.unit,one_mul] at he
  exact (le_abs_self _).trans he

lemma total : Rungs.weight M h (f+w) ≤ limitWeight S := by
  have e := H.energy_le
  rw [← endpoint,along,one_mul,H.unit,mul_one] at e
  have hc := (abs_le.mp (H.small.diag (f+w))).1
  have hh := mul_le_mul_of_nonneg_right (margin_le H.ground) (weight_nn M h (f+w))
  have hk : h^3 ≤ 1 := pow_le_one₀ H.hpos.le H.upper
  rw [Rungs.weight,H.unit,mul_one] at hc hh
  rw [limitWeight,Rungs.weight,H.unit,mul_one]
  linarith only [hc,hh,e,hk,sq_nonneg (h*m),le_abs_self S.d,abs_nonneg S.d]

lemma ground_le : Rungs.weight M h f ≤ limitWeight S := by
  have ht := H.total
  rw [H.bottom.weight_add H.rest H.ground] at ht
  exact le_trans (le_add_of_nonneg_right (weight_nn M h w)) ht

end State

end Corner.SmallEnergy
