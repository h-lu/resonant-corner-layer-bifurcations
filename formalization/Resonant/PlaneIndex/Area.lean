module
public import Resonant.GridArea.Count
public import Resonant.WindowArea.Length

@[expose] public noncomputable section
namespace Corner.PlaneIndex
open Set Filter Topology MeasureTheory
open scoped Classical ContDiff Real RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 460000
open GridArea (lineMain)
open ModeRank (grid)
variable {v : Normal} {M : Cylinder} {r : ℕ} {d : Data 2} {D : Set (E 2)}
  {h : ℝ} {U Y : Family 2} {X : Fin r → Set (E 2)} {T : Fin r → Cylinder}
  {S : Fin r → Levels} {F : Fin r → Traveling}

lemma unit : omega 1 = 2 := by
  rw [omega,Measure.real,EuclideanSpace.volume_ball]
  simp only [Fintype.card_fin,Nat.cast_one,pow_one,ENNReal.ofReal_one,one_mul,
    Real.Gamma_add_one (show (1:ℝ)/2 ≠ 0 by norm_num),Real.Gamma_one_half_eq]
  rw [show Real.sqrt π / (1/2 * Real.sqrt π) = 2 by field_simp [Real.sqrt_pos.mpr Real.pi_pos]]
  exact ENNReal.toReal_ofReal zero_le_two

lemma constant (hd : Geometry d) (hD : Label d D) (hm : PlaneModel v d D M) (x : ℝ) :
    (fderiv ℝ M.γ x).toLinearMap.normDet • d.κ (M.γ x) ^ (1/3:ℝ) = 1 / M.ρ := by
  have hy : M.γ x ∈ D := hm.2.2.2.1 ▸ mem_range_self x
  have hκ := hd.positive _ (hD.1 hy)
  have hi : M.a x * d.κ (M.γ x)^(1/3:ℝ) = 1 := by
    rw [(hm.2.2.2.2.1 x).2,← Real.rpow_add hκ,show (-1/3:ℝ)+1/3=0 by norm_num,Real.rpow_zero]
  rw [WindowArea.norm_det,ContinuousLinearMap.coe_coe,fderiv_apply_one_eq_deriv,
    (hm.1.2.2.2.2.2.1 x).2,smul_eq_mul,div_mul_eq_mul_div,hi]

lemma domain (hm : PlaneModel v d D M) : M.γ '' Ico 0 period = D := by
  have hp := (hm.1.2.2.1 _ (show M.γ ∈ ({M.γ,M.n} : Set (ℝ → E 2)) by simp)).2
  rw [← hm.2.2.2.1]
  refine Subset.antisymm (image_subset_range _ _) ?_
  rintro _ ⟨x,rfl⟩
  exact ⟨_,toIcoMod_mem_Ico' hm.1.2.1 x,hp.sub_zsmul_eq _⟩

lemma area (hd : Geometry d) (hD : Label d D) (hm : PlaneModel v d D M) :
    (∫ y in D, d.κ y ^ (1/3:ℝ) ∂Corner.area 2) = period / M.ρ := by
  have hc := (hm.1.2.2.1 _ (show M.γ ∈ ({M.γ,M.n} : Set (ℝ → E 2)) by simp)).1
  have he := TauCeti.integral_image_eq_integral_normDet_fderiv_smul measurableSet_Ico
    (fun x _ => hc.differentiable (by simp) x) (fun x _ => WindowArea.injective hm.1 x)
    hm.2.2.1 (fun x => d.κ x ^ (1/3:ℝ))
  rw [Module.finrank_self,domain hm] at he
  simp_rw [constant hd hD hm] at he
  rw [setIntegral_const,Measure.real,Real.volume_Ico,sub_zero,ENNReal.toReal_ofReal hm.1.2.1.le,
    smul_eq_mul,← mul_div_assoc,mul_one] at he
  rw [Diameter.area_eq,show (2-1:ℕ) = 1 by decide,he]

end Corner.PlaneIndex
