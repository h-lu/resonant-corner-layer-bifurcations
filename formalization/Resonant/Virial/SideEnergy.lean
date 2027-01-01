module
public import Resonant.Virial.Linear

@[expose] public noncomputable section
namespace Corner.Virial
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N : ℕ} {d : Data N} {x y : E N} {r C h : ℝ}
open Counting Physical
variable {A K c a t s : ℝ} {u z : E N} {D : Set (E N)} {U : Family N}
    {f g φ : Field N} {W : Coeff N} {v : Normal} {X : E N → E N}
open RefBuild Outside
variable {T : Collar d} {χ : Line} {B : ℝ}

open Flatten
def tangent (T : Collar d) (φ : Field N) (x : E N) :=
  proj (gradient T.ρ x) (gradient φ x)

def side (T : Collar d) (h : ℝ) (φ : Field N) :=
  (band d).indicator (fun x => h^2 * ‖tangent T φ x‖^2)

lemma side_nonneg (T : Collar d) (h : ℝ) (φ : Field N) (x : E N) :
    0 ≤ side T h φ x := indicator_nonneg (fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)) _

lemma side_int (hd : Geometry d) (T : Collar d) (h : ℝ) (hf : ClassicalField d φ) :
    Integrable (side T h φ) := by
  have hp : ContinuousOn (gradient T.ρ) (band d) :=
    fun _ hx => (normal_reg' (band_region T hx)).continuousAt.continuousWithinAt
  have hg := (grad hf).mono (show band d ⊆ d.closed from fun _ hx => hx.1)
  have ht : ContinuousOn (tangent T φ) (band d) := hg.sub ((hp.inner (𝕜 := ℝ) hg).smul hp)
  exact ((continuousOn_const.mul (ht.norm.pow 2)).integrableOn_compact
    (band_compact hd)).integrable_indicator (band_compact hd).measurableSet

lemma proj_sq (hu : ‖u‖ = 1) (z : E N) :
    ‖proj u z‖^2 = ‖z‖^2 - ⟪u,z⟫^2 := by
  rw [proj_eq,height_eq,norm_sub_sq_real,norm_smul,hu,mul_one,Real.norm_eq_abs,sq_abs,
    real_inner_smul_right,real_inner_comm u z]
  ring

lemma curve (u : E N) {L : E N →L[ℝ] E N} (hb : ‖L‖ ≤ B) : |⟪u,L u⟫| ≤ B * ‖u‖^2 := by
  refine (abs_real_inner_le_norm ..).trans ?_
  exact (mul_le_mul_of_nonneg_left ((L.le_opNorm u).trans
    (mul_le_mul_of_nonneg_right hb (norm_nonneg _))) (norm_nonneg _)).trans_eq (by ring)

lemma Bounds.quad (hd : Geometry d) (hb : Bounds T B) (hg : Mask χ K)
    (hx : x ∈ band d) (hh : h ∈ Ioc (0:ℝ) 1) (u : E N) :
    ⟪u,fderiv ℝ (stretch T χ (Real.sqrt h)) x u⟫ - ⟪gradient T.ρ x,u⟫^2 ≤
      lin B K * (Real.sqrt h * weight d h x) * ‖u‖^2 := by
  have hn := unit hd (band_region T hx)
  have hp : |⟪gradient T.ρ x,u⟫| ≤ ‖u‖ := by
    simpa only [hn,one_mul] using abs_real_inner_le_norm (gradient T.ρ x) u
  have ht : ⟪gradient T.ρ x,u⟫^2 ≤ ‖u‖^2 := by
    simpa using pow_le_pow_left₀ (abs_nonneg _) hp 2
  rw [stretch_d hg (band_region T hx),inner_add_right,real_inner_smul_right,
    real_inner_smul_right,real_inner_comm (gradient T.ρ x) u]
  let a := factor χ (Real.sqrt h) (T.ρ x)
  let b := change χ (T.ρ x/Real.sqrt h)
  have hj := (le_abs_self (a*⟪u, fderiv ℝ (gradient T.ρ) x u⟫)).trans
    ((abs_mul ..).le.trans (mul_le_mul_of_nonneg_left (Virial.curve u (hb.curve _ hx)) (abs_nonneg a)))
  have hk := mul_le_mul (le_abs_self (b-1)) ht (sq_nonneg _) (abs_nonneg _)
  have hl := mul_le_mul_of_nonneg_right (hb.error hg hx hh) (sq_nonneg ‖u‖)
  unfold a at hj
  unfold b at hk
  linarith only [hj,hk,hl]

lemma Bounds.kinetic (hd : Geometry d) (hb : Bounds T B) (hg : Mask χ K)
    (hh : h ∈ Ioc (0:ℝ) 1) (ht : Real.sqrt h ≤ d.r₀) (φ : Field N) :
    side T h φ x ≤ h^2 * (‖gradient φ x‖^2 -
      ⟪gradient φ x,fderiv ℝ (stretch T χ (Real.sqrt h)) x (gradient φ x)⟫) +
      lin B K * (Real.sqrt h * weight d h x) * (h^2 * ‖gradient φ x‖^2) := by
  by_cases he : x ∈ band d
  · rw [side,indicator_of_mem he,tangent,proj_sq (unit hd (band_region T he))]
    linarith only [mul_le_mul_of_nonneg_left (hb.quad hd hg he hh (gradient φ x)) (sq_nonneg h)]
  have hn : x ∉ tsupport (stretch T χ (Real.sqrt h)) :=
    fun h => he (stretch_support T hg (Real.sqrt_pos.mpr hh.1) ht h)
  rw [side,indicator_of_notMem he,fderiv_of_notMem_tsupport ℝ hn]
  simp only [zero_apply,inner_zero_right,sub_zero]
  have hl := lin_pos hb.pos hg.pos
  have hw := zero_le_one.trans (weight_ge hh.1 d x)
  positivity

end Corner.Virial
