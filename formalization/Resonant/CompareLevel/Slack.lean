module
public import Resonant.CompareLevel.Bounds
public import Resonant.Effective.Potential
public import Resonant.Compare.Reduction

@[expose] public noncomputable section
namespace Corner.CompareLevel
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 470000
open Physical Outside
open SliceForm (tang tang_inner symmetry perp)
open Virial (divergence)
open Compression (window short)
variable {N n : ℕ} {d : Data N} {x y z e w : E N} {D : Set (E N)} {T : Collar d}
  {f g u p q V : Field N} {X Y : E N → E N} {χ η : Line} {v : Normal} {W : Coeff N}
  {r a b c h C ε δ : ℝ} {i j m : ℕ}
open Surface (C2 Sheet grad energy form op)
variable {B : Sheet N} {ρ : Field N} {ξ ζ : B.space} {l ℓ : ℝ}
open TubeCost (Ready Params)
open TangentCost (trial)
open RayForm (amplitude)
variable {P : Params} {U : Family N} {τ : Collar B.d}
  {u₁ u₂ : Space B.hd} {k : ℕ}
variable {s : SurfaceSpec.DataSet B (h^2) V 1} {t : Setup B.d U h 1 1}
  (H : Ready P v τ B.D U W χ h) (hm : SurfaceSpec.Matches s v W h)

lemma ready_strict (hv : Calibrated v) (hd : Geometry d) (T : Collar d) (hl : Label d D)
    (hu : Reference v d D U) (hw : Expansion v d D U W) :
    ∃ (P : Params) (χ : Line), ∀ᶠ h in 𝓝[>] (0:ℝ), Ready P v T D U W χ h ∧
      ∀ y ∈ D, |RadialCost.potential v d W h y| ≤ P.A-1 := by
  obtain ⟨P,χ,hP⟩ := TubeCost.ready hv hd T hl hu hw
  refine ⟨{ P with A := P.A+1, ha := add_pos P.ha one_pos },χ,?_⟩
  filter_upwards [hP] with h H
  exact ⟨⟨H.cal,H.geom,H.label,H.cut,H.pos,H.setup,H.outside,H.cross,H.coerce,H.row,
    fun y hy => (H.bounded _ hy).trans (le_add_of_nonneg_right zero_le_one),H.diag⟩,
    fun y hy => (H.bounded _ hy).trans (by simp)⟩

include hm
lemma strict_floor (S : SurfaceSpec.Expansion s) (k : ℕ)
    (hA : ∀ y ∈ B.D, |RadialCost.potential v B.d W h y| ≤ P.A-1) :
    -P.A < S.val k := by
  obtain ⟨f,hf,_⟩ := SurfacePDE.regularity (S.eig k)
  have hg := surface_eq hm hf (-(P.A-1))
  rw [S.eig k,real_inner_self_eq_norm_sq,S.ortho.1 k,one_pow,mul_one,mul_one] at hg
  have hn : 0 ≤ TubeCost.energy v B.d B.D W h (-(P.A-1)) f := by
    apply setIntegral_nonneg B.measurable
    intro y hy
    have hl := (abs_le.mp (hA _ hy)).1
    exact add_nonneg (sq_nonneg _) (mul_nonneg (sub_nonneg.mpr hl) (sq_nonneg _))
  rw [hg] at hn
  linarith

end Corner.CompareLevel
