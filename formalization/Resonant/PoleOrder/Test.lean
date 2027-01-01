module
public import Resonant.PoleOrder.Excess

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

lemma force_bound (he : Equation M h m f u) (hf : rapidWave f) (ha : waveNorm f ≤ A)
    (hw : normE M h w ≤ normE M h u) :
    |(⟪w,operator S M h m u⟫_ℂ).re| ≤ Real.sqrt period*A * |normE M h u| := by
  rw [he]
  refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm ..).trans ?_)
  rw [mul_comm (Real.sqrt period*A),abs_of_nonneg (ModeCut.nn ..),PoleInverse.norm_rep (read (Meridian.mem hf))]
  exact mul_le_mul ((mass_le ..).trans hw) (mul_le_mul_of_nonneg_left ha (Real.sqrt_nonneg _))
    (mul_nonneg (Real.sqrt_nonneg _) (Quartic.wave_nonneg _)) (ModeCut.nn ..)

lemma patch_bound (hd : Strip.Valid M h) (hε : 0 < ε)
    (he : ∀ u : graph S.A, |energy (Strip.patch S M h) u| ≤ ε * Rungs.weight M h u)
    (hw : normE M h w ≤ normE M h u) :
    |(⟪w,Strip.patch S M h u⟫_ℂ).re| ≤ ε * normE M h u ^ 2 := by
  rw [sq,← mul_assoc]
  exact (PoleForm.cross (hd.symm_patch S) he w u).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hw hε.le) (ModeCut.nn ..))

def initial (S : Scale) (G : Block v P) (κ τ : Bool) (x : ℝ) (R : Regime ι) (N D : ι → ℕ) :=
  fun i => vector S G κ τ x (R.h i) (N i) (D i)

include H₀ hs
lemma test (κ τ : Bool) (he : ∀ i, normE (G.Y x) (R.h i) (Z i) ≤ size S G κ τ x R N D i) :
    Lower R (size S G κ τ x R N D) (fun i =>
      (⟪Z i,ModeCut.free S (G.Y x) (R.h i) (degree κ (D i))
        (initial S G κ τ x R N D i)⟫_ℂ).re) := by
  let U := initial S G κ τ x R N D
  let E := size S G κ τ x R N D
  have hu : Lower R E (fun i => (⟪Z i,operator S (G.Y x) (R.h i) (degree κ (D i))
      (U i)⟫_ℂ).re) := by
    obtain ⟨A,hA,ha⟩ := PoleSource.sources H₀
    refine (linear R E).mul_abs (C := Real.sqrt period*A) (by positivity) ?_
    filter_upwards [ha,PoleInverse.equations H₀ hs κ τ] with i hi hj
    exact force_bound hj.1.eq hj.1.rapid (hi τ).first (he i)
  have hp : Lower R E (fun i => (⟪Z i,Strip.patch S (G.Y x) (R.h i) (U i)⟫_ℂ).re) := by
    apply tiny
    intro ε hε
    filter_upwards [PoleForm.patch_small H₀ hs hε,PoleSource.allowed H₀] with i hi hj
    exact patch_bound hj.1.valid hε hi (he i)
  refine (hu.sub hp).congr (Eventually.of_forall fun i => ?_)
  rw [ModeCut.operator_eq,Complex.add_re,add_sub_cancel_right]

lemma free (κ τ : Bool) : Lower R (size S G κ τ x R N D) (fun i =>
    energy (ModeCut.free S (G.Y x) (R.h i) (degree κ (D i))) (initial S G κ τ x R N D i)) :=
  test (Z := initial S G κ τ x R N D) H₀ hs κ τ (fun _ => le_rfl)

lemma high (κ τ : Bool) : Lower R (size S G κ τ x R N D)
    (fun i => excess v (G.Y x) (R.h i) (initial S G κ τ x R N D i)) := by
  obtain ⟨γ,hg⟩ := Rungs.ground G.cal hs
  have ha := G.cal.a_pos
  have hp := hg.pos
  have ht := test (Z := fun i => ModeCut.keep higher (initial S G κ τ x R N D i)) H₀ hs κ τ
    (fun _ => ModeCut.contract ..)
  exact ht.mul_abs (C := 1+v.a/γ) (by positivity)
    (Eventually.of_forall fun _ => excess_bound hg ha ..)

end Corner.PoleOrder
