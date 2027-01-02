module
public import Resonant.WindowArea.Plane
public import Resonant.Tube.PatchFormula

@[expose] public noncomputable section
namespace Corner.WindowArea
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {v : Normal} {Y : Cylinder} {L : Levels} {ψ : Traveling}
    {N k n m j i M : ℕ} {a b c r s t C A B H p θ ε δ ρ η h x y D : ℝ}
    {d : Data N} {U : Family N} {f : Field N} {σ : Bool}
open Centers MeanWindow SingularPatch
open scoped ENNReal
open WindowGap
variable {ι X : Type} {I : Set ℝ} {V : ι → Set ℝ} {R : ℝ} {z : ℕ → ℕ → ℝ}
open WindowSum
variable {S : Scheme v Y L p} {T C₀ : ℝ} {gen : Bool} {K : Set ℝ}
open WindowRate
open scoped Real
variable {q : ℝ × ℝ → ℝ≥0∞} {w : ℝ≥0∞}
variable {d₃ : Data 3} {U₃ : Family 3} {f₃ : Field 3}
    {d₂ : Data 2} {U₂ : Family 2} {f₂ : Field 2}

lemma norm_det (L : ℝ →ₗ[ℝ] E 2) : L.normDet = ‖L 1‖ := by
  have hh := L.normDet_sq_eq_det_gram (OrthonormalBasis.singleton Unit ℝ)
  rw [Matrix.det_unique,Matrix.gram_apply,real_inner_self_eq_norm_sq] at hh
  have hs : L.normDet^2 = ‖L 1‖^2 := by simpa using hh
  exact (sq_eq_sq₀ L.normDet_nonneg (norm_nonneg _)).mp hs

lemma integrand_constant (hv : Calibrated v) (hd : Geometry d₂)
    (hm : PlaneModel v d₂ d₂.surface Y) (x : ℝ) :
    (fderiv ℝ Y.γ x).toLinearMap.normDet • Real.sqrt (alpha v d₂ (Y.γ x)) =
      Real.sqrt v.a / Y.ρ := by
  have hy : Y.γ x ∈ d₂.surface := hm.2.2.2.1 ▸ mem_range_self x
  have hκ := hd.positive _ hy
  have he : Real.sqrt (d₂.κ (Y.γ x) ^ (2/3:ℝ)) = d₂.κ (Y.γ x) ^ (1/3:ℝ) := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul hκ.le]
    norm_num
  have hi : Y.a x * d₂.κ (Y.γ x)^(1/3:ℝ) = 1 := by
    rw [(hm.2.2.2.2.1 x).2,← Real.rpow_add hκ,show (-1/3:ℝ)+1/3=0 by norm_num,Real.rpow_zero]
  rw [norm_det,ContinuousLinearMap.coe_coe,fderiv_apply_one_eq_deriv,
    (hm.1.2.2.2.2.2.1 x).2,smul_eq_mul,alpha,Real.sqrt_mul hv.a_pos.le,he]
  calc
    _ = (Y.a x * d₂.κ (Y.γ x) ^ (1/3:ℝ)) * (Real.sqrt v.a / Y.ρ) := by ring
    _ = _ := by rw [hi,one_mul]

lemma injective (hm : ModelSmooth Y) (x : ℝ) : Function.Injective (fderiv ℝ Y.γ x) := by
  have h : deriv Y.γ x ≠ 0 := norm_pos_iff.mp (by
    rw [(hm.2.2.2.2.2.1 x).2]
    exact div_pos (hm.2.2.2.2.2.1 x).1 hm.1)
  intro a b he
  have hl (c : ℝ) : fderiv ℝ Y.γ x c = c • deriv Y.γ x := by
    rw [← fderiv_apply_one_eq_deriv,← map_smul,smul_eq_mul,mul_one]
  rw [hl,hl] at he
  exact smul_left_injective ℝ h he

lemma parametrization (hm : PlaneModel v d₂ d₂.surface Y) :
    Y.γ '' Ico 0 period = d₂.surface := by
  have hp := (hm.1.2.2.1 _ (show Y.γ ∈ ({Y.γ,Y.n} : Set (ℝ → E 2)) by simp)).2
  rw [← hm.2.2.2.1]
  refine Subset.antisymm (image_subset_range _ _) ?_
  rintro _ ⟨x,rfl⟩
  exact ⟨_,toIcoMod_mem_Ico' hm.1.2.1 x,hp.sub_zsmul_eq _⟩

theorem normalise (hv : Calibrated v) (hd : Geometry d₂) (hm : PlaneModel v d₂ d₂.surface Y) :
    curveConstant v d₂ = projected v Y.ρ := by
  have hc := (hm.1.2.2.1 _ (show Y.γ ∈ ({Y.γ,Y.n} : Set (ℝ → E 2)) by simp)).1
  have he := TauCeti.integral_image_eq_integral_normDet_fderiv_smul measurableSet_Ico
    (fun x _ => hc.differentiable (by simp) x) (fun x _ => injective hm.1 x)
    hm.2.2.1 (fun x => Real.sqrt (alpha v d₂ x))
  rw [Module.finrank_self,parametrization hm] at he
  simp_rw [integrand_constant hv hd hm] at he
  rw [setIntegral_const,Measure.real,Real.volume_Ico,sub_zero,ENNReal.toReal_ofReal hm.1.2.1.le,
    smul_eq_mul] at he
  rw [curveConstant,Diameter.area_eq,show (2-1:ℕ) = 1 by decide,he,projected,period]
  field_simp [Real.pi_ne_zero]
  ring

end Corner.WindowArea
