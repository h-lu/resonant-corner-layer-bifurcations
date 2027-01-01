module
public import Resonant.PoleOrder.Test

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

def mass (S : Scale) (G : Block v P) (κ τ : Bool) (x : ℝ) (R : Regime ι) (N D : ι → ℕ) :=
  fun i => Rayleigh.mass (initial S G κ τ x R N D i)

def leading (v : Normal) (x s μ : ℝ) := 2*(1-s)/x*(v.a-μ) - 2*s/x*μ

lemma mass_le_size (S : Scale) (G : Block v P) (κ τ : Bool) (x : ℝ) (R : Regime ι)
    (N D : ι → ℕ) (i : ι) : |mass S G κ τ x R N D i| ≤ (size S G κ τ x R N D i)^2 := by
  rw [size,normE_sq,mass,abs_of_nonneg (show 0 ≤ Rayleigh.mass _ from sq_nonneg _)]
  exact mass_weight ..

include H₀ hs
lemma central (κ τ : Bool) : Lower R (size S G κ τ x R N D) (fun i =>
    energy (Strip.central S (G.Y x) (R.h i)) (initial S G κ τ x R N D i) +
      energyLimit v s κ * mass S G κ τ x R N D i) := by
  have ht := drift (PoleInverse.degree_limit H₀ κ)
    (Eventually.of_forall (mass_le_size S G κ τ x R N D))
  refine ((free H₀ hs κ τ).sub ht).congr (Eventually.of_forall fun i => ?_)
  rw [ModeCut.free,Rayleigh.energy_add]
  unfold mass
  ring

lemma size_error (κ τ : Bool) : Lower R (size S G κ τ x R N D) (fun i =>
    size S G κ τ x R N D i ^ 2 -
      (S.d - energyLimit v s κ)*mass S G κ τ x R N D i) := by
  refine (central H₀ hs κ τ).congr (Eventually.of_forall fun i => ?_)
  rw [size,normE_sq,Rungs.weight]
  unfold mass initial
  ring

lemma angular (κ τ : Bool) : Lower R (size S G κ τ x R N D) (fun i =>
    angularEnergy (G.Y x) (R.h i) (initial S G κ τ x R N D i) -
      (v.a-energyLimit v s κ)*mass S G κ τ x R N D i) := by
  refine ((central H₀ hs κ τ).sub (high H₀ hs κ τ)).congr (Eventually.of_forall fun i => ?_)
  unfold excess mass
  ring

theorem coefficient (κ τ : Bool) : Lower R (size S G κ τ x R N D) (fun i =>
    slopes G κ τ x R N D Y T i +
      leading v x s (energyLimit v s κ) * mass S G κ τ x R N D i) := by
  refine ((pairing H₀ hs κ τ).sub ((angular H₀ hs κ τ).scale (2*(1-s)/x))).congr
    (Eventually.of_forall fun i => ?_)
  unfold principal main leading mass initial
  ring

end Corner.PoleOrder
