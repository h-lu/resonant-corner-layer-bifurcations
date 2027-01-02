module
public import Resonant.PoleOrder.Coefficient

@[expose] public noncomputable section
namespace Corner.PoleOrder
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000


variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {f g f₁ f₂ g₁ g₂ : Wave} {a b x y z h c r s t C A B ε δ ρ η : ℝ} {n m j i : ℕ}
  {K : Set ℝ} {U : ℝ → Levels} {σ τ : Bool} {l k d q : ℕ}
  {S : Meridian.Scale}
variable {E : ℕ → ℕ → Set ℝ} {F : Set ℝ}
open ShapeStrip (Block)
open Away (Regime)
variable {P : Revolution} {G : Block v P} {ι : Type} {R : Regime ι} {N D : ι → ℕ}
  {X Y T : ι → ℝ}
open PoleCount (Double Point Local)
variable {X₁ X₂ : ι → ℝ}
variable (H₀ : Double G K x R N D s σ Y T)
open Meridian Strip
open Rayleigh (energy)
open ModeCut (normE normE_sq mass_le)
open GroundBand (angularEnergy bounded_kinetic mass_weight)
open PolePath
variable {p : Plane} {u w e : graph S.A} {D₀ : ι → ℕ} {μ γ : ℝ}
variable (hs : S.L.potential = v.lower)
open ModeLocal (place Equation represented)
open ModeProduct (solve moment)
open PoleGap (Wide degree)
open PoleSource (force Sources)
open Quartic (Gap)
open PoleForm (changeOp Coercive cost cost_pos Difference)
variable {Q : Op S} {M' : Cylinder} {u₁ u₂ : graph S.A}
variable {κ ν : Bool}
variable {V W U₀ U₁ U₂ : ι → ℝ} {E₀ : ι → ℝ} {Z : ι → graph S.A}
open PoleInverse (Solution vector amount energyLimit)
open PoleForm (main)

open SlowSup (Controlled)
def inverse (G : Block v P) (κ τ : Bool) (x : ℝ) (R : Regime ι) (N D : ι → ℕ) :=
  fun i => solve v (G.Y x) (R.h i) (degree κ (D i)) (force G τ x (R.h i) (N i) (D i))

include H₀ hs
lemma mass_eq (κ τ : Bool) : ∀ᶠ i in R.l, mass S G κ τ x R N D i =
    period * waveNorm (inverse G κ τ x R N D i)^2 :=
  (PoleInverse.equations H₀ hs κ τ).mono fun _ he => he.1.represents.norm_sq

lemma mass_iff (κ τ : Bool) : Bounded R (mass S G κ τ x R N D) ↔
    Controlled R 0 (inverse G κ τ x R N D) := by
  have hp := Meridian.positive
  constructor
  · rintro ⟨C,hC,hc⟩
    refine ⟨(PoleInverse.equations H₀ hs κ τ).mono (fun _ he => he.1.solved.1),
      Real.sqrt (C/period),by positivity,?_⟩
    filter_upwards [mass_eq H₀ hs κ τ,hc] with i he hi
    rw [he,mul_comm] at hi
    rw [zpow_zero,mul_one]
    exact ⟨Quartic.wave_nonneg _,Real.le_sqrt_of_sq_le ((le_div_iff₀ hp).mpr
      ((le_abs_self _).trans hi))⟩
  intro h
  obtain ⟨C,hC,hc⟩ := h.norm
  refine ⟨period*C^2,by positivity,?_⟩
  filter_upwards [mass_eq H₀ hs κ τ,hc] with i he hi
  rw [zpow_zero,mul_one] at hi
  rw [he,abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hi.1 hi.2 2) hp.le

lemma bounded (κ τ : Bool) (h : Controlled R 0 (inverse G κ τ x R N D)) :
    Bounded R (slopes G κ τ x R N D Y T) := by
  have hm := (mass_iff H₀ hs κ τ).mpr h
  have he := (size_error H₀ hs κ τ).add
    ((hm.scale (S.d - energyLimit v s κ)).lower (size S G κ τ x R N D))
  have hb : Bounded R (size S G κ τ x R N D) :=
    Lower.square (he.congr (Eventually.of_forall fun _ => by ring))
  have hu := (coefficient H₀ hs κ τ).bounded hb
  exact (hu.sub (hm.scale (leading v x s (energyLimit v s κ)))).congr
    (Eventually.of_forall fun _ => by ring)

lemma converse (κ τ : Bool) (hn : leading v x s (energyLimit v s κ) ≠ 0)
    (hb : Bounded R (slopes G κ τ x R N D Y T)) :
    Controlled R 0 (inverse G κ τ x R N D) := by
  have hu := (coefficient H₀ hs κ τ).sub (hb.lower (size S G κ τ x R N D))
  have hm : Lower R (size S G κ τ x R N D) (mass S G κ τ x R N D) :=
    Lower.of_scale (hu.congr (Eventually.of_forall fun _ => by ring)) hn
  have he := (size_error H₀ hs κ τ).add (hm.scale (S.d - energyLimit v s κ))
  exact (mass_iff H₀ hs κ τ).mp (hm.bounded
    (Lower.square (he.congr (Eventually.of_forall fun _ => by ring))))

end Corner.PoleOrder
