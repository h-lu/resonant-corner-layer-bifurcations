module
public import Resonant.RayMoment.Slope

@[expose] public noncomputable section
namespace Corner.RayMoment
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 520000
open Physical Outside Compression Velocity NormalGap RayForm
open SliceForm (tang tang_inner field size dot physical flat left right)
variable {N n : ℕ} {d : Data N} {x y z e w : E N} {D : Set (E N)} {T : Collar d}
  {u ψ p q : Field N} {U : Family N} {X Y : ℝ → E N} {χ η f g F G : Line}
  {v : Normal} {W : Coeff N} {r s t a b c h C B K M A L ε δ l R : ℝ} {i j m : ℕ}

def connection (d : Data N) (p : E N × ℝ) :=
  (joint d p)⁻¹ • fderiv ℝ (joint d) p

lemma smooth (hd : Geometry d) (hy : y ∈ d.surface) (hr : r ∈ window d) :
    ContDiffAt ℝ 1 (connection d) (y,r) := by
  have h := joint_reg hd hy hr
  exact ((h.of_le (m := 1) (by decide)).inv (half_pos hd hy hr).ne').smul
    (h.fderiv_right (m := 1) (by decide))

lemma lip (hd : Geometry d) : ∃ K > 0, ∀ y ∈ d.surface, ∀ r ∈ window d,
    ‖connection d (y,r) - connection d (y,0)‖ ≤ K * |r| := by
  let S := d.surface ×ˢ window d
  have ht : LocallyLipschitzOn S (connection d) := by
    intro p hp
    obtain ⟨K,A,hA,hK⟩ := (smooth hd hp.1 hp.2).exists_lipschitzOnWith
    exact ⟨K,A,mem_nhdsWithin_of_mem_nhds hA,hK⟩
  obtain ⟨K,hK⟩ := ht.exists_lipschitzOnWith_of_compact (hd.surface_compact.prod isCompact_Icc)
  refine ⟨(K:ℝ)+1,by positivity,fun y hy r hr => ?_⟩
  have hz : (0:ℝ) ∈ window d := abs_le.mp (by rw [abs_zero]; exact hd.tube.1.le)
  have h := hK.norm_sub_le (x := (y,r)) ⟨hy,hr⟩ (y := (y,0)) ⟨hy,hz⟩
  simpa [Prod.norm_def,Real.norm_eq_abs] using h.trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (a := (K:ℝ)) zero_le_one)
      (norm_nonneg _))

lemma horizontal (hd : Geometry d) (hy : y ∈ d.surface) (hr : r ∈ window d) (e : E N) :
    connection d (y,r) (e,0) =
      (halfJac d y r)⁻¹ * fderiv ℝ (fun z => halfJac d z r) y e := by
  have hf := ((joint_reg hd hy hr).differentiableAt (by decide)).hasFDerivAt.comp
    (f := fun z => (z,r)) y ((hasFDerivAt_id (𝕜 := ℝ) y).prodMk (hasFDerivAt_const r y))
  exact congrArg ((halfJac d y r)⁻¹ * ·) (DFunLike.congr_fun hf.fderiv e).symm

lemma zero (hd : Geometry d) (hy : y ∈ d.surface) (e : E N) :
    connection d (y,0) (e,0) = 0 := by
  have hz : (0:ℝ) ∈ window d := abs_le.mp (by rw [abs_zero]; exact hd.tube.1.le)
  rw [horizontal hd hy hz]
  simp [halfJac,Tube.jac_zero]

lemma vertical (hd : Geometry d) (hy : y ∈ d.surface) (hr : r ∈ window d) :
    connection d (y,r) (0,1) = logarithmic d y r := by
  rw [logarithmic,half_deriv hd hy hr,div_eq_inv_mul]
  rfl

structure Regular (d : Data N) (K : ℝ) : Prop where
  pos : 0 < K
  slope : ∀ y ∈ d.surface, ∀ r ∈ window d, |logarithmic d y r - logarithmic d y 0| ≤ K * |r|
  cross : ∀ y ∈ d.surface, ∀ r ∈ window d,
    ‖tang d y (fun z => halfJac d z r)‖ ≤ K * |r| * halfJac d y r

lemma regular (hd : Geometry d) : ∃ K, Regular d K := by
  obtain ⟨K,hK,h⟩ := lip hd
  have hz : (0:ℝ) ∈ window d := abs_le.mp (by rw [abs_zero]; exact hd.tube.1.le)
  have hu (y) (hy : y ∈ d.surface) (r) (hr : r ∈ window d) (p : E N × ℝ) :=
    ((connection d (y,r) - connection d (y,0)).le_opNorm p).trans
      (mul_le_mul_of_nonneg_right (h _ hy _ hr) (norm_nonneg _))
  refine ⟨K,hK,fun y hy r hr => ?_,fun y hy r hr => ?_⟩
  · simpa only [sub_apply,vertical hd hy hr,vertical hd hy hz,
      Real.norm_eq_abs,Prod.norm_def,norm_zero,norm_one,max_eq_right zero_le_one,mul_one]
      using hu _ hy _ hr (0,1)
  refine (SliceForm.contract hd hy _).trans ?_
  rw [TauCeti.norm_gradient_eq_norm_fderiv]
  have hp := half_pos hd hy hr
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun e => ?_
  have hh := hu _ hy _ hr (e,0)
  rw [sub_apply,horizontal hd hy hr,zero hd hy,sub_zero,
    Real.norm_eq_abs,abs_mul,abs_inv,abs_of_pos hp,inv_mul_le_iff₀ hp,Prod.norm_def,
    norm_zero,max_eq_left (norm_nonneg _)] at hh
  rw [Real.norm_eq_abs]
  exact hh.trans_eq (by ring)

end Corner.RayMoment
