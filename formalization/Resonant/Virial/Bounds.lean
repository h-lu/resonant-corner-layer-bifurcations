module
public import Resonant.Virial.Stretch
public import Resonant.Virial.Divergence
public import Resonant.Zoom.Outer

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

structure Bounds (T : Collar d) (B : ℝ) : Prop where
  pos : 0 < B
  near : ∀ x ∈ band d, |T.ρ x| ≤ B * |d.q x|
  far : ∀ x ∈ d.closed, x ∉ band d → 1 ≤ B * |d.q x|
  curve : ∀ x ∈ band d, ‖fderiv ℝ (gradient T.ρ) x‖ ≤ B
  trace : ∀ x ∈ band d, |divergence (gradient T.ρ) x| ≤ B

lemma bounds (hd : Geometry d) (T : Collar d) : ∃ B, Bounds T B := by
  obtain ⟨c,hc,hl⟩ := compact_lower (band_compact hd)
    (p := ratio T) (fun _ hx => (ratio_smooth hd T _ (band_region T hx)).continuousAt.continuousWithinAt)
    (fun _ hx => (ratio_pos hd T).2 _ (band_region T hx))
  obtain ⟨a,ha,hg⟩ := Zoom.outside_gap hd
  have ht : ContinuousOn (fderiv ℝ (gradient T.ρ)) (band d) :=
    fun _ hx => ((normal_reg' (band_region T hx)).continuousAt_fderiv
      (by decide)).continuousWithinAt
  obtain ⟨b,hb⟩ := (band_compact hd).exists_bound_of_continuousOn ht
  have hu : ContinuousOn (divergence (gradient T.ρ)) (band d) := by
    unfold divergence
    refine continuousOn_finsetSum _ fun i _ => ?_
    exact (EuclideanSpace.proj i : E N →L[ℝ] ℝ).continuous.comp_continuousOn
      (ht.clm_apply continuousOn_const)
  obtain ⟨z,hz⟩ := (band_compact hd).exists_bound_of_continuousOn hu
  let M := max (max c⁻¹ a⁻¹) (max b z)
  have h₁ : c⁻¹ ≤ M := le_max_of_le_left (le_max_left ..)
  have h₂ : a⁻¹ ≤ M := le_max_of_le_left (le_max_right ..)
  have h₃ : b ≤ M := le_max_of_le_right (le_max_left ..)
  have h₄ : z ≤ M := le_max_of_le_right (le_max_right ..)
  refine ⟨M,(inv_pos.mpr hc).trans_le h₁,?_,?_,fun x hx => (hb x hx).trans h₃,
    fun x hx => (Real.norm_eq_abs _).symm.le.trans ((hz x hx).trans h₄)⟩
  · intro x hx
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h₁ (abs_nonneg _))
    rw [le_inv_mul_iff₀ hc,ratio_mul hd (band_region T hx),abs_mul]
    exact mul_le_mul_of_nonneg_right ((hl x hx).trans (le_abs_self _)) (abs_nonneg _)
  intro x hx he
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h₂ (abs_nonneg _))
  rw [le_inv_mul_iff₀ ha,mul_one]
  refine hg x ⟨hx,?_⟩
  rintro ⟨y,hy,t,ht,rfl⟩
  exact he (at_band hd T hy (abs_lt.mpr ht).le)

lemma trace_eq (hd : Geometry d) (hg : Mask χ K) (hx : x ∈ region T) (r : ℝ) :
    divergence (stretch T χ r) x =
    factor χ r (T.ρ x) * divergence (gradient T.ρ) x + change χ (T.ρ x / r) := by
  have he : ∑ i, (gradient T.ρ x i)^2 = 1 := by
    rw [← EuclideanSpace.real_norm_sq_eq,unit hd hx,one_pow]
  simp only [divergence,stretch_d hg hx,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,inner_standard,
    Finset.sum_add_distrib,← Finset.mul_sum]
  simp_rw [mul_assoc,← sq,← Finset.mul_sum,he,mul_one]

end Corner.Virial
