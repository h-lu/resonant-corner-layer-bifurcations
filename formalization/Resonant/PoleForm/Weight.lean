module
public import Resonant.PoleSource.Source

@[expose] public noncomputable section
namespace Corner.PoleForm
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Crossing Centers

variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {f g : Line} {a b x y z h c r s t C A B ε δ ρ η : ℝ} {n m j i : ℕ}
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

lemma weight_le (M M' : Cylinder) (h t : ℝ) (he : (t*M'.ρ)^2 ≤ 2*(h*M.ρ)^2)
    (u : graph S.A) : Rungs.weight M' t u ≤ 2 * Rungs.weight M h u := by
  rw [Rungs.weight_eq,Rungs.weight_eq]
  linarith only [mul_le_mul_of_nonneg_right he (sq_nonneg ‖Meridian.X S.A u‖),
    sq_nonneg ‖J S.A u‖,sq_nonneg ‖Meridian.Z S.A u‖,sq_nonneg ‖Meridian.B S.A u‖]

include H₀
lemma comparable :
    ∀ᶠ i in R.l, ∀ r ∈ uIcc x (Y i), ∀ h ∈ uIcc (R.h i) (T i),
      ∀ u : graph S.A, Rungs.weight (G.Y r) h u ≤ 2 * Rungs.weight (G.Y x) (R.h i) u := by
  apply every
  intro X₁ X₂ h
  have hx := xpos H₀
  have ht := (((scale H₀ h).mul (shape H₀ h)).pow 2)
  rw [one_mul] at ht
  filter_upwards [R.pos,ht.eventually (ge_mem_nhds
    (show x^2 < 2*x^2 by nlinarith))] with i hi he u
  apply weight_le
  change (X₂ i*X₁ i)^2 ≤ 2*(R.h i*x)^2
  change (X₂ i/R.h i*X₁ i)^2 ≤ 2*x^2 at he
  rw [div_mul_eq_mul_div,div_pow,div_le_iff₀ (by positivity)] at he
  exact he.trans_eq (by ring)

omit H₀
lemma tested_energy {Q : GroundForm.Array3} (hm : ModelSmooth M) (hh : 0 ≤ h)
    (hD : Rungs.constant M ≤ B) (he : GroundForm.Estimates h A k Q)
    (u : graph S.A) :
    |energy (GroundForm.assemble S Q) u| ≤ GroundForm.bound A B h k * Rungs.weight M h u := by
  refine (Complex.abs_re_le_norm _).trans ((he.operator_bound hm hh hD u u).trans_eq ?_)
  rw [mul_assoc,← sq,Real.sq_sqrt (Rungs.weight_nn ..)]

end Corner.PoleForm
