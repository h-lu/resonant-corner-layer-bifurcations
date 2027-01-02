module
public import Resonant.PoleForm.Secant

@[expose] public noncomputable section
namespace Corner.PoleForm
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000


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

def Coercive (S : Scale) (M : Cylinder) (h : ℝ) :=
  ∀ (m : ℕ) (u : graph S.A), normE M h u ^ 2 ≤ 2 * (energy (operator S M h m) u +
    |S.d| * ‖J S.A u‖^2)

include H₀ hs in
lemma coercive : ∀ᶠ i in R.l, Coercive S (G.Y x) (R.h i) := by
  filter_upwards [patch_small H₀ hs (by norm_num : 0 < (1:ℝ)/2)] with i hi m u
  rw [normE_sq,expand]
  have ht := (abs_le.mp (hi u)).1
  simp only [correction,Rungs.weight,Rayleigh.mass] at ht
  rw [Rungs.weight,Rayleigh.mass]
  linarith only [ht,mul_le_mul_of_nonneg_right (le_abs_self S.d) (sq_nonneg ‖J S.A u‖),
    mul_nonneg (sq_nonneg (R.h i*m)) (sq_nonneg ‖J S.A u‖)]

def cost (S : Scale) := 2 + 2*|S.d|

lemma cost_pos (S : Scale) : 0 < cost S := by unfold cost; positivity

lemma algebra (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : 0 ≤ a)
    (he : z^2 ≤ 2 * (x*y + a*x^2)) : z ≤ (2+2*a)*x + y := by
  apply le_of_sq_le_sq _ (by positivity)
  linarith only [he,sq_nonneg x,sq_nonneg y,sq_nonneg (a*x),
    mul_nonneg ha (sq_nonneg x),mul_nonneg hx hy,mul_nonneg (mul_nonneg ha hx) hy]

lemma energy_le {f : Wave} (hc : Coercive S M h) (he : ModeLocal.Equation M h m f u) :
    normE M h u ≤ cost S * ‖J S.A u‖ + ‖rep f‖ := by
  apply algebra (norm_nonneg _) (norm_nonneg _) (abs_nonneg _)
  refine (hc m u).trans (mul_le_mul_of_nonneg_left
    (add_le_add_left ?_ _) (by norm_num))
  rw [energy,he]
  exact (Complex.re_le_norm _).trans (norm_inner_le_norm ..)

lemma residual_le (hc : Coercive S M h) (ha : 0 ≤ A)
    (he : |energy (operator S M h m) u| ≤ A * normE M h u) :
    normE M h u ≤ 2*A + cost S * ‖J S.A u‖ := by
  have hx := ModeCut.nn M h u
  have hy := norm_nonneg (J S.A u)
  have ht := hc m u
  have hu := (le_abs_self _).trans he
  have hd := abs_nonneg S.d
  unfold cost
  apply le_of_sq_le_sq _ (by positivity)
  linarith only [ht,hu,sq_nonneg (normE M h u - 2*A),sq_nonneg ‖J S.A u‖,
    sq_nonneg (|S.d| * ‖J S.A u‖),mul_nonneg hd (sq_nonneg ‖J S.A u‖),
    mul_nonneg ha hy,mul_nonneg (mul_nonneg ha hd) hy]

end Corner.PoleForm
