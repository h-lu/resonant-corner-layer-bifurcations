module
public import Resonant.PoleInverse.Gap

@[expose] public noncomputable section
namespace Corner.PoleInverse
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

def state (S : Scale) (v : Normal) (M : Cylinder) (h : ℝ) (m : ℕ) (f : Wave) :=
  place S (solve v M h m f)

structure Solution (v : Normal) (M : Cylinder) (h : ℝ) (m : ℕ) (f : Wave)
    (u : graph S.A) : Prop where
  rapid : rapidWave f
  solved : CInverse v M h m f (solve v M h m f)
  represents : Rep (J S.A u) (solve v M h m f)
  eq : Equation M h m f u

include hs in
lemma solution (hv : Calibrated v) (hd : Strip.Valid M h) (hz : Gap v M h m)
    (hf : rapidWave f) : Solution v M h m f (state S v M h m f) := by
  have hi := ModeProduct.solved hv hd hz hf
  exact ⟨hf,hi,place_rep S hi.1,ModeLocal.equation hd hs hf hi⟩

lemma Solution.magnitude (he : Solution v M h m f u) :
    ‖J S.A u‖ = Real.sqrt period * waveNorm (solve v M h m f) := norm_rep he.represents

lemma Solution.pairing (he : Solution v M h m f u) :
    (⟪J S.A u,rep f⟫_ℂ).re = period * moment v M h m f := by
  rw [← inner_conj_symm,Complex.conj_re,(read (Meridian.mem he.rapid)).scalar he.represents,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]; rfl

lemma source_bound (he : Sources f g δ A) (u : graph S.A) :
    |(⟪J S.A u,rep g - rep f⟫_ℂ).re| ≤ (Real.sqrt period * A) * |δ| * normE M h u := by
  have hf := read (Meridian.mem he.left)
  have hg := read (Meridian.mem he.right)
  have ht := (Complex.abs_re_le_norm _).trans (norm_inner_le_norm (J S.A u) (rep g - rep f))
  rw [norm_rep (hg.sub hf)] at ht
  refine ht.trans ((mul_le_mul (mass_le M h u)
    (mul_le_mul_of_nonneg_left he.diff (Real.sqrt_nonneg _))
    (mul_nonneg (Real.sqrt_nonneg _) (Quartic.wave_nonneg _)) (ModeCut.nn ..)).trans_eq ?_)
  ring

lemma residual_eq (hu : Equation M h m f u) (hw : Equation M' t m g w) (e : graph S.A) :
    (⟪e,operator S M h m (w-u)⟫_ℂ).re =
      (⟪J S.A e,rep g-rep f⟫_ℂ).re -
      (⟪e,(operator S M' t m - operator S M h m) w⟫_ℂ).re := by
  rw [map_sub,sub_apply,inner_sub_right,inner_sub_right,inner_sub_right,hu,hw]
  simp only [Complex.sub_re]
  ring

lemma residual (hu : Equation M h m f u) (hw : Equation M' t m g w)
    (he : Sources f g δ A)
    (ht : Difference M h (operator S M' t m - operator S M h m) δ B) :
    Residual M h m (w-u) ((Real.sqrt period*A + B*normE M h w) * |δ|) := by
  intro e
  rw [residual_eq hu hw]
  exact (abs_sub _ _).trans ((add_le_add (source_bound (h := h) (M := M) he e)
    (ht e w)).trans_eq (by ring))

end Corner.PoleInverse
