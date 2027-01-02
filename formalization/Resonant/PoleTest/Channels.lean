module
public import Resonant.PoleTest.Ground

@[expose] public noncomputable section
namespace Corner.PoleTest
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
open PoleOrder (Bounded slopes leading)
open SlowSup (Controlled Estimates)
open ModeGap (Setting Track ScaleLimit)
open ModeLocal (Gaps Inverse)
open ModeSource (spin spin_rapid)
variable {U₀' W' : ι → Wave} {Z₀ : ι → ℤ}
variable (H₁ : Setting v S (G.Y x) (G.levels x) (ShapeFrame.waves G x))

def frequency (s : ℝ) (κ τ : Bool) :=
  if κ then (if τ then (4:ℝ) else 4-4*s) else (if τ then 4*s else 0)

include H₀
lemma limiting (κ τ : Bool) :
    ScaleLimit R v (G.Y x) (fun i => degree κ (D i)) (ModeProduct.carrier τ N)
      (frequency s κ τ) := by
  cases κ <;> cases τ
  · exact ModeGap.zero_limit R v (G.Y x)
  · exact H₀.track.first_limit
  · exact H₀.track.second_limit
  exact H₀.track.both_limit

lemma gaps (κ : Bool) : Gaps R v (G.Y x) (fun i => degree κ (D i)) := by
  cases κ
  · exact H₀.track.gap₀
  exact H₀.track.gap₂

include H₁
lemma equations (κ τ : Bool) : Inverse R v (G.Y x) (fun i => degree κ (D i))
    (fun i => force G τ x (R.h i) (N i) (D i)) (PoleOrder.inverse G κ τ x R N D) :=
  ModeProduct.solved_along H₁.toEstimates (gaps H₀ κ)
    (ModeProduct.model H₁ H₀.along τ).center.control.rapid

lemma away (κ τ : Bool) (hn : frequency s κ τ ≠ 1) :
    PoleOrder.Bounded R (slopes G κ τ x R N D Y T) := by
  obtain ⟨_,hg⟩ := H₁.ground
  have hf (i : ι) : |(ModeProduct.carrier τ N i : ℝ)| ≤ 2*N i := by
    cases τ
    · simp [ModeProduct.carrier]
    exact ModeGap.twice_size N i
  obtain ⟨_,_,ho⟩ := (limiting H₀ κ τ).disk H₁.toEstimates H₀.track.bound
    (Eventually.of_forall hf) hn
  exact PoleOrder.bounded H₀ hg.potential κ τ
    (ho.control H₁.toEstimates H₀.track.large (gaps H₀ κ)
      (ModeProduct.model H₁ H₀.along τ).center (equations H₀ H₁ κ τ))

lemma resonant [R.l.NeBot] (κ τ : Bool) (hp : frequency s κ τ = 1)
    (hn : PoleOrder.leading v x s (energyLimit v s κ) ≠ 0) :
    ¬PoleOrder.Bounded R (slopes G κ τ x R N D Y T) := by
  intro hb
  obtain ⟨_,hg⟩ := H₁.ground
  have hl := limiting H₀ κ τ
  rw [hp] at hl
  exact incompatible H₁.toEstimates hl (ModeProduct.model H₁ H₀.along τ)
    (equations H₀ H₁ κ τ) (PoleOrder.converse H₀ hg.potential κ τ hn hb)

end Corner.PoleTest
