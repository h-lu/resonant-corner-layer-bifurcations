module
public import Resonant.GroundBand.Level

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

def equation (T : Op S) (a : ℝ) (u : graph S.A) :=
  ∀ w, cross T w u = a * (⟪J S.A w,J S.A u⟫_ℂ).re

lemma eigen (he : P.Eigen a u) : equation P.T a u := by
  intro w
  rw [cross,(P.eigen_iff _ _).mp he,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero]

lemma equation.energy_eq (H : equation T a u) : energy T u = a * Rayleigh.mass u := by
  simpa only [Rayleigh.mass_eq,energy,cross] using H u

lemma equation.full (H : equation (operator S M h m) a u) :
    energy (central S M h) u + energy (patch S M h) u + (h*m)^2 * Rayleigh.mass u =
      a * Rayleigh.mass u := by
  have ht := H.energy_eq
  rw [← endpoint,along,one_mul] at ht
  exact ht

lemma equation.test (H : equation (operator S M h m) a (f+w)) (he : Split S M h γ f w) :
    energy (central S M h) w + energy (patch S M h) w + cross (patch S M h) w f +
      (h*m)^2 * Rayleigh.mass w = a * Rayleigh.mass w := by
  have hh := H w
  simp only [cross,operator,plus_pair,add_apply,map_add,inner_add_right,Complex.add_re,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    he.mass_zero,zero_add,Rayleigh.mass_eq] at hh
  have hc := he.central_zero
  unfold cross at hc
  unfold energy cross
  linarith only [hh,hc]

structure ModeAt (v : Normal) (S : Scale) (M : Cylinder) (h γ C a : ℝ) (n m : ℕ)
    (u : graph S.A) : Prop extends LevelAt v S M h γ C a n m where
  eqn : equation (operator S M h m) a u

namespace ModeAt
variable (H : ModeAt v S M h γ C a n m u)
include H

lemma size : Rungs.weight M h u ≤ 2 * Rungs.radius S γ * Rayleigh.mass u := by
  have h₁ := (abs_le.mp (H.small.diag u)).1
  have h₂ := mul_le_mul_of_nonneg_right (margin_le H.ground) (weight_nn M h u)
  have hm : 0 ≤ Rayleigh.mass u := sq_nonneg _
  have ha := mul_le_mul_of_nonneg_right (abs_le.mp H.level).2 hm
  have hb := mul_le_mul_of_nonneg_right (le_abs_self S.d) hm
  have hc := mul_nonneg (sq_nonneg (h*m)) hm
  have ht := H.eqn.full
  rw [Rungs.radius,Rungs.weight]
  rw [Rungs.weight] at h₁ h₂
  linarith only [h₁,h₂,ha,hb,hc,ht,mul_nonneg H.ground.pos.le hm,mul_nonneg (abs_nonneg S.d) hm]

end ModeAt

end Corner.GroundBand
