module
public import Resonant.Flatten.Metric

/-! A boundary chart whose differential carries the conormal to the
flat normal all along the seam. This avoids a jump of mixed entries in
the reflected operator. -/
@[expose] public noncomputable section
namespace Corner.Flatten
open MeasureTheory Set Filter Topology Metric TopologicalSpace TauCeti Elliptic
open scoped RealInnerProductSpace ContDiff NNReal Distributions
set_option autoImplicit false
variable {N : ℕ} {e x y v : E N} {r : ℝ}
variable {s : ℝ} {V f : Field N} {Ω : Set (E N)} {F Φ : E N → E N}
variable {a : E N} {q : Field N}

def tilt (e z : E N) := e - ⟪z,z⟫⁻¹ • proj e z
def align (a e : E N) (q : Field N) (y : E N) :=
  proj e (y-a) + q y • tilt e (gradient q y)

lemma tilt_height (he : ‖e‖ = 1) (z) : height e (tilt e z) = 1 := by
  rw [tilt,map_sub,map_smul,height_one he,height_proj he,smul_zero,sub_zero]

lemma tilt_at (he : ‖e‖ = 1) : tilt e e = e := by
  simp [tilt,proj_eq,height_one he]

lemma tilt_cancel (e : E N) {z : E N} (hz : z ≠ 0) :
    proj e z + ⟪z,z⟫ • tilt e z = ⟪z,z⟫ • e := by
  rw [tilt,smul_sub,smul_inv_smul₀ (inner_self_ne_zero.mpr hz)]
  abel

lemma align_height (he : ‖e‖ = 1) (a : E N) (q : Field N) (y) :
    height e (align a e q y) = q y := by
  rw [align,map_add,map_smul,tilt_height he,height_proj he,smul_eq_mul,mul_one,zero_add]

lemma align_origin (e : E N) (hq : q a = 0) : align a e q a = 0 := by
  simp [align,hq]

lemma tilt_smooth (e : E N) (hq : ContDiffAt ℝ 4 q y) (hn : gradient q y ≠ 0) :
    ContDiffAt ℝ 3 (fun z => tilt e (gradient q z)) y := by
  have h := hq.gradient_right (by decide : (3 : ℕ∞ω) + 1 ≤ 4)
  exact contDiffAt_const.sub (((h.inner ℝ h).inv (inner_self_ne_zero.mpr hn)).smul
    ((proj e).contDiff.contDiffAt.comp y h))

lemma align_smooth (a e : E N) (hq : ContDiffAt ℝ 4 q y) (hn : gradient q y ≠ 0) :
    ContDiffAt ℝ 3 (align a e q) y :=
  ((proj e).contDiff.contDiffAt.comp y (contDiffAt_id.sub contDiffAt_const)).add
    ((hq.of_le (by decide)).smul (tilt_smooth e hq hn))


lemma align_d (a e : E N) (hq : ContDiffAt ℝ 4 q y) (hz : q y = 0) (hn : gradient q y ≠ 0)
    (v : E N) :
    fderiv ℝ (align a e q) y v = proj e v + ⟪gradient q y,v⟫ • tilt e (gradient q y) := by
  have h := ((proj e).hasFDerivAt.comp y ((hasFDerivAt_id (𝕜 := ℝ) y).sub_const a)).add
    ((hq.differentiableAt (by decide)).hasFDerivAt.smul
      ((tilt_smooth e hq hn).differentiableAt (by decide)).hasFDerivAt)
  change fderiv ℝ ((⇑(proj e) ∘ fun z => id z - a) + q • fun z => tilt e (gradient q z)) y v = _
  rw [h.fderiv,inner_gradient_left]
  simp [hz]

lemma align_id (he : ‖e‖ = 1) (hq : ContDiffAt ℝ 4 q a) (hz : q a = 0) (hg : gradient q a = e) :
    HasFDerivAt (align a e q) (ContinuousLinearMap.id ℝ _) a := by
  have hn : gradient q a ≠ 0 := hg.symm ▸ unit_ne he
  have hh := ((align_smooth a e hq hn).differentiableAt (by decide)).hasFDerivAt
  convert hh using 1
  ext v
  rw [align_d a e hq hz hn,hg,tilt_at he,← height_eq,proj_add]
  rfl

lemma align_seam (a : E N) (he : ‖e‖ = 1) (hq : ContDiffAt ℝ 4 q y)
    (hz : q y = 0) (hn : gradient q y ≠ 0) :
    ∃ t : ℝ, fderiv ℝ (align a e q) y ((fderiv ℝ (align a e q) y).adjoint e) = t • e := by
  have h : (fderiv ℝ (align a e q) y).adjoint e = gradient q y := by
    apply ext_inner_right ℝ
    intro w
    rw [ContinuousLinearMap.adjoint_inner_left,← height_eq,align_d _ _ hq hz hn,map_add,
      map_smul,height_proj he,tilt_height he,smul_eq_mul,mul_one,zero_add]
  rw [h,align_d _ _ hq hz hn]
  exact ⟨_,tilt_cancel e hn⟩

end Corner.Flatten
