module
public import Resonant.Elliptic.Tangential
public import TauCeti.Analysis.InnerProductSpace.HyperplaneReflection
public import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-! Flat patches in the same Euclidean space, with an arbitrary unit
inward direction. -/
@[expose] public noncomputable section
namespace Corner.Flatten
open MeasureTheory Set Filter Topology Metric TopologicalSpace TauCeti Elliptic
open scoped RealInnerProductSpace ContDiff NNReal Distributions
set_option autoImplicit false
variable {N : ℕ} {e x y v : E N} {r : ℝ}

def height (e : E N) : E N →L[ℝ] ℝ := innerSL ℝ e
def proj (e : E N) : E N →L[ℝ] E N :=
  ContinuousLinearMap.id ℝ _ - (height e).smulRight e
def R (e : E N) : E N ≃ₗᵢ[ℝ] E N := (ℝ ∙ e)ᗮ.reflection

abbrev B (N : ℕ) (r : ℝ) : Opens (E N) := ⟨ball 0 r,isOpen_ball⟩
abbrev upper (e : E N) (r : ℝ) : Opens (E N) :=
  ⟨ball 0 r ∩ {x | 0 < height e x},isOpen_ball.inter
    (isOpen_lt continuous_const (height e).continuous)⟩
abbrev lower (e : E N) (r : ℝ) : Opens (E N) :=
  ⟨ball 0 r ∩ {x | height e x < 0},isOpen_ball.inter
    (isOpen_lt (height e).continuous continuous_const)⟩

lemma unit_ne (he : ‖e‖ = 1) : e ≠ 0 := norm_ne_zero_iff.mp (by rw [he]; norm_num)

lemma height_eq (e x : E N) : height e x = ⟪e,x⟫ := rfl

lemma height_rev (e x : E N) : height e x = ⟪x,e⟫ := real_inner_comm x e

lemma height_one (he : ‖e‖ = 1) : height e e = 1 := by
  rw [height_eq,real_inner_self_eq_norm_sq,he,one_pow]

lemma proj_eq (e x : E N) : proj e x = x - height e x • e := rfl

lemma height_proj (he : ‖e‖ = 1) (x : E N) : height e (proj e x) = 0 := by
  rw [proj_eq,map_sub,map_smul,smul_eq_mul,height_one he,mul_one,sub_self]

lemma proj_add (e x : E N) : proj e x + height e x • e = x := sub_add_cancel _ _

lemma proj_eq_self (h : height e x = 0) : proj e x = x := by rw [proj_eq,h,zero_smul,sub_zero]

lemma reflect_eq (he : ‖e‖ = 1) (x : E N) : R e x = x - (2 * height e x) • e := by
  rw [R,reflection_orthogonal_singleton_apply_div_norm_sq,he,one_pow,div_one,height_eq]

@[simp] lemma reflect_twice (e x : E N) : R e (R e x) = x :=
  Submodule.reflection_reflection _ _

lemma reflect_inner (e x y : E N) : ⟪R e x,y⟫ = ⟪x,R e y⟫ := by
  simpa only [reflect_twice] using (R e).inner_map_map x (R e y)

lemma reflect_e (he : ‖e‖ = 1) : R e e = -e := by
  rw [reflect_eq he,height_one he,mul_one,two_smul]
  abel

lemma reflect_tangent (he : ‖e‖ = 1) (hx : height e x = 0) : R e x = x := by
  rw [reflect_eq he,hx,mul_zero,zero_smul,sub_zero]

lemma height_R (he : ‖e‖ = 1) (x : E N) : height e (R e x) = -height e x := by
  rw [height_rev,reflect_inner,reflect_e he,inner_neg_right,height_rev]

@[simp] lemma R_ball (e x : E N) (r : ℝ) : R e x ∈ ball 0 r ↔ x ∈ ball 0 r := by
  simp only [mem_ball,dist_zero_right,LinearIsometryEquiv.norm_map]

lemma R_upper (he : ‖e‖ = 1) (x : E N) (r : ℝ) : R e x ∈ upper e r ↔ x ∈ lower e r := by
  change R e x ∈ ball 0 r ∧ 0 < height e (R e x) ↔ _
  rw [R_ball,height_R he,neg_pos]
  rfl

lemma R_lower (he : ‖e‖ = 1) (x : E N) (r : ℝ) : R e x ∈ lower e r ↔ x ∈ upper e r := by
  rw [← R_upper he,reflect_twice]

lemma ae_off (he : ‖e‖ = 1) :
    ∀ᵐ x ∂(volume : Measure (E N)), height e x ≠ 0 := by
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp
    (Measure.addHaar_setOf_inner_eq volume (unit_ne he) 0)] with y hy
  rw [height_rev]
  exact hy

lemma ball_le {s : ℝ} (h : s ≤ r) : B N s ≤ B N r := ball_subset_ball h

lemma ae_halves (he : ‖e‖ = 1) {r : ℝ} :
    ∀ᵐ x ∂volume.restrict (ball (0 : E N) r), x ∈ upper e r ∨ x ∈ lower e r := by
  filter_upwards [ae_restrict_mem isOpen_ball.measurableSet,ae_restrict_of_ae (ae_off he)]
    with x hx hn
  rcases lt_or_gt_of_ne hn with h|h
  · exact Or.inr ⟨hx,h⟩
  · exact Or.inl ⟨hx,h⟩

end Corner.Flatten
