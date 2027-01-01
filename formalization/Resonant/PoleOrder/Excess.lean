module
public import Resonant.PoleOrder.Pairing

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

def higher := {q : Meridian.Index | q.1 ≠ 0}

def excess (v : Normal) (M : Cylinder) (h : ℝ) (u : graph S.A) :=
  energy (central S M h) u + v.a * Rayleigh.mass u - angularEnergy M h u

lemma series (v : Normal) (M : Cylinder) (h : ℝ) (u : graph S.A) :
    HasSum (fun q : Meridian.Index => (S.L.lam q.1 + v.a) * Meridian.amount S u q)
      (excess v M h u) := by
  refine (((Rungs.series S M h u).add ((Rungs.mass_sum S u).mul_left v.a)).sub
    (GroundBand.kinetic M h u)).congr ?_
  intro I
  apply Finset.sum_congr rfl
  intro q _
  dsimp only [Rungs.symbol]
  ring

lemma excess_pos (hg : Rungs.Ground v S γ) (M : Cylinder) (h : ℝ) (u : graph S.A) :
    0 ≤ excess v M h u := by
  apply hasSum_le _ (hasSum_zero) (series v M h u)
  intro q
  refine mul_nonneg ?_ (amount_nonneg ..)
  linarith only [hg.bottom,S.L.ordered (Nat.zero_le q.1)]

lemma coeff (hg : Rungs.Ground v S γ) (ha : 0 < v.a) (M : Cylinder) (h : ℝ)
    (m : ℕ) {q : Meridian.Index} (hq : q ∈ higher) :
    S.L.lam q.1 + v.a ≤ (1+v.a/γ) * ModeCut.value S M h m q := by
  have he : S.L.lam q.1 ≤ ModeCut.value S M h m q :=
    le_trans (le_add_of_nonneg_right (sq_nonneg _)) (le_add_of_nonneg_right (sq_nonneg _))
  have hf := mul_le_mul_of_nonneg_left ((hg.gap q.1 hq).trans he) (div_pos ha hg.pos).le
  rw [div_mul_cancel₀ _ hg.pos.ne'] at hf
  linarith only [he,hf]

theorem excess_bound (hg : Rungs.Ground v S γ) (ha : 0 < v.a) (M : Cylinder)
    (h : ℝ) (m : ℕ) (u : graph S.A) :
    |excess v M h u| ≤ (1+v.a/γ) * |(⟪ModeCut.keep higher u,ModeCut.free S M h m u⟫_ℂ).re| := by
  rw [abs_of_nonneg (excess_pos hg ..),← ModeCut.form_keep (ModeCut.mem higher u) u]
  have hp := hg.pos
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity))
  apply hasSum_le _ (series v M h u) ((ModeCut.sum M h m (ModeCut.keep higher u)).mul_left _)
  intro q
  rw [ModeCut.amount_of]
  split
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (coeff hg ha M h m ‹_›) (amount_nonneg ..)
  · have hz : q.1 = 0 := not_ne_iff.mp (show q ∉ higher from ‹_›)
    rw [hz,hg.bottom]; simp

end Corner.PoleOrder
