module
public import Resonant.PoleOrder.Linear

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

def sec (G : Block v P) (κ τ : Bool) (x y h t : ℝ) (n m : ℕ) :=
  period * (amount G κ τ y t n m - amount G κ τ x h n m) / (y-x)

def errSource (S : Scale) (f g : Wave) (u w : graph S.A) (δ : ℝ) :=
  (⟪J S.A (u+w),rep g-rep f⟫_ℂ).re / δ

def errForm (Q : Op S) (u w : graph S.A) (δ : ℝ) :=
  (⟪u,Q (w-u)⟫_ℂ).re / δ

lemma identity (hd : Strip.Valid M h)
    (hu : Solution v M h m f u) (hw : Solution v M' t m g w) (δ : ℝ) :
    period * (moment v M' t m g - moment v M h m f) / δ +
        energy (operator S M' t m - operator S M h m) u / δ =
      errSource S f g u w δ - errForm (operator S M' t m - operator S M h m) u w δ := by
  have hi := hu.pairing
  have hj := hw.pairing
  have h₁ := congrArg Complex.re (hw.eq u)
  have h₂ := congrArg Complex.re (hu.eq w)
  rw [PoleForm.symm (hd.symm S m)] at h₂
  simp only [errSource,errForm,energy,map_add,map_sub,sub_apply,inner_add_left,
    inner_sub_right,Complex.add_re,Complex.sub_re]
  rw [← add_div,← sub_div,hi,hj,← h₁,← h₂]
  ring

lemma source_estimate (hδ : δ ≠ 0) (he : Sources f g δ A) (ha : 0 < A)
    (hc : normE M h (w-u) ≤ 1 * (1 + normE M h u)) :
    |errSource S f g u w δ| ≤ Real.sqrt period*A * (1 + 3 * normE M h u) := by
  have hw : normE M h w ≤ normE M h u + normE M h (w-u) := by
    simpa using PoleForm.triangle M h u (w-u)
  have hl : normE M h (u+w) ≤ 1 + 3*normE M h u := by
    linarith only [PoleForm.triangle M h u w,hw,hc]
  rw [errSource,abs_div,div_le_iff₀ (abs_pos.mpr hδ),mul_right_comm _ _ |δ|]
  exact (PoleInverse.source_bound (M := M) (h := h) he (u+w)).trans
    (mul_le_mul_of_nonneg_left hl (by positivity))

lemma form_estimate (hδ : δ ≠ 0) (he : Difference M h Q δ B) (hb : 0 < B)
    (hc : normE M h (w-u) ≤ ε * (1 + normE M h u)) :
    |errForm Q u w δ| ≤ B * normE M h u * (ε * (1 + normE M h u)) := by
  rw [errForm,abs_div,div_le_iff₀ (abs_pos.mpr hδ)]
  have hn := ModeCut.nn M h u
  exact (he u (w-u)).trans ((mul_le_mul_of_nonneg_left hc (by positivity)).trans_eq (by ring))

end Corner.PoleOrder
