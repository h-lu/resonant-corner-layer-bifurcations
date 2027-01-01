module
public import Resonant.PoleOrder.Bounds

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

lemma constant (R : Regime ι) (a : ℝ) : Bounded R (fun _ => a) :=
  ⟨|a|+1,by positivity,Eventually.of_forall fun _ => (lt_add_one _).le⟩

lemma linear (R : Regime ι) (E : ι → ℝ) : Lower R E E := by
  intro ε hε
  refine ⟨1/ε,by positivity,Eventually.of_forall fun i => ?_⟩
  apply le_of_mul_le_mul_left _ hε
  rw [mul_add,mul_div_cancel₀ _ hε.ne',← sq_abs]
  nlinarith only [sq_nonneg (ε*|E i|-1),sq_nonneg (ε*|E i|)]

lemma tiny (he : ∀ ε > 0, ∀ᶠ i in R.l, |X i| ≤ ε * E₀ i^2) : Lower R E₀ X :=
  fun _ hε => ⟨1,one_pos,(he _ hε).mono fun _ hi =>
    hi.trans (le_add_of_nonneg_right zero_le_one)⟩

lemma drift (ht : Tendsto X R.l (𝓝 a)) (he : ∀ᶠ i in R.l, |Y i| ≤ E₀ i^2) :
    Lower R E₀ (fun i => (X i-a)*Y i) := by
  have hu := (ht.sub_const a).abs
  rw [sub_self,abs_zero] at hu
  apply tiny
  intro ε hε
  filter_upwards [he,hu.eventually (ge_mem_nhds hε)] with i hi hj
  rw [abs_mul]
  exact mul_le_mul hj hi (abs_nonneg _) hε.le

lemma mixed (hc : 0 < C)
    (he : ∀ ε > 0, ∀ᶠ i in R.l, |X i| ≤ C * E₀ i * (ε*(1+E₀ i))) :
    Lower R E₀ X := by
  intro ε hε
  have hp : 0 < ε/(2*C) := by positivity
  refine ⟨ε, hε,?_⟩
  filter_upwards [he _ hp] with i hi
  refine hi.trans ?_
  have ha : E₀ i ≤ 1 + E₀ i^2 := by nlinarith only [sq_nonneg (E₀ i-1)]
  field_simp
  linarith only [mul_le_mul_of_nonneg_left ha hε.le,hε,ha]

lemma first_order (he : ∀ᶠ i in R.l, |X i| ≤ C * (1 + 3*E₀ i)) : Lower R E₀ X := by
  refine ((((constant R 1).lower E₀).add ((linear R E₀).scale 3)).scale C).mono ?_
  filter_upwards [he] with i hi
  exact hi.trans (le_abs_self _)

lemma Lower.mul_abs (hx : Lower R E₀ X) (hc : 0 ≤ C) (he : ∀ᶠ i in R.l, |Y i| ≤ C * |X i|) :
    Lower R E₀ Y := by
  refine (hx.scale C).mono ?_
  filter_upwards [he] with i hi
  rwa [abs_mul,abs_of_nonneg hc]

end Corner.PoleOrder
