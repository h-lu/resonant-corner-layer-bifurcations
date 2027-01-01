module
public import Resonant.Flatten.Split
public import Resonant.Flatten.HalfParts

/-! Integration by parts after folding the upper half-ball. The two
parities are applied to the tangent and normal components separately. -/
@[expose] public noncomputable section
namespace Corner.Flatten
open MeasureTheory Set Filter Topology Metric TopologicalSpace TauCeti Elliptic
open scoped RealInnerProductSpace ContDiff NNReal Distributions
set_option autoImplicit false
variable {N : ℕ} {e x y v : E N} {r : ℝ}
variable {φ : Field N}

lemma supp_R (e : E N) (hs : tsupport φ ⊆ ball 0 r) :
    tsupport (φ ∘ R e) ⊆ ball 0 r :=
  fun y hy => (R_ball e y r).mp (hs (tsupport_comp_subset_preimage φ (R e).continuous hy))

lemma test_R (e : E N) (hφ : ContDiff ℝ 1 φ) (x v : E N) :
    fderiv ℝ (φ ∘ R e) x v = fderiv ℝ φ (R e x) (R e v) := by
  rw [((hφ.differentiable (by decide) _).hasFDerivAt.comp x (R e).hasFDerivAt).fderiv]
  rfl

lemma odd_bound (he : ‖e‖ = 1) {K : ℝ≥0} (h : LipschitzWith K φ) (x) :
    |(φ - φ ∘ R e) x * height e e| ≤ ((K:ℝ)*2) * |height e x| := by
  rw [height_one he,mul_one,Pi.sub_apply,Function.comp_apply,← Real.dist_eq]
  refine (h.dist_le_mul x (R e x)).trans ?_
  rw [dist_eq_norm,reflect_eq he,sub_sub_cancel,norm_smul,Real.norm_eq_abs,he,mul_one,
    abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),mul_assoc]

def evenExpr (u : W (upper e r)) (v : E N) (φ : Field N) (x : E N) :=
  fderiv ℝ φ x v * evenVal e (W1p.value u) x + φ x * ⟪evenGrad e (W1p.gradient u) x,v⟫

lemma evenExpr_split (he : ‖e‖ = 1) (u : W (upper e r)) (v : E N)
    (hφ : ContDiff ℝ 1 φ) (hx : 0 < height e x) :
    evenExpr u v φ x + evenExpr u v φ (R e x) =
    expr u (proj e v) (φ + φ ∘ R e) x + height e v * expr u e (φ - φ ∘ R e) x := by
  have a := (hφ.differentiable (by decide) x).hasFDerivAt
  have b := ((hφ.comp (R e).contDiff).differentiable (by decide) x).hasFDerivAt
  simp only [evenExpr,ev_R he,ev_pos _ hx.le,grad_pos _ hx.le,grad_R he _ hx,
    reflect_inner,expr,(a.add b).fderiv,(a.sub b).fderiv,add_apply,
    sub_apply,test_R e hφ,Pi.add_apply,Pi.sub_apply,Function.comp_apply,
    reflect_e he,map_neg,reflect_eq he v,proj_eq,
    map_sub,map_smul,smul_eq_mul,inner_sub_right,real_inner_smul_right]
  ring


lemma evenExpr_zero (he : ‖e‖ = 1) (u : W (upper e r)) (v : E N)
    (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ ball 0 r)
    (hi : IntegrableOn (evenExpr u v φ) (ball 0 r)) :
    (∫ x in ball 0 r, evenExpr u v φ x) = 0 := by
  have hR := hφ.comp (R e).contDiff
  have hc' : HasCompactSupport (φ ∘ R e) := hc.comp_homeomorph (R e).toHomeomorph
  have hs' := union_subset hs (supp_R e hs)
  have h₁ := half_parts u (proj e v) (hφ.add hR) (hc.add hc')
    ((tsupport_add φ (φ ∘ R e)).trans hs') le_rfl
    (fun x => by simp [height_proj he])
  obtain ⟨K,hK⟩ := hφ.lipschitzWith_of_hasCompactSupport hc (by decide)
  have h₂ := half_parts u e (hφ.sub hR) (hc.sub hc')
    ((tsupport_sub φ (φ ∘ R e)).trans hs') (by positivity) (odd_bound he hK)
  rw [split_int he hi]
  refine (integral_congr_ae (g := fun x => expr u (proj e v) (fun y => φ y + (φ ∘ R e) y) x +
    height e v * expr u e (fun y => φ y - (φ ∘ R e) y) x) ?_).trans ?_
  · filter_upwards [ae_restrict_mem (upper e r).isOpen.measurableSet] with x hx
    exact evenExpr_split he u v hφ (x := x) hx.2
  · rw [integral_add (int_expr u _ (hφ.add hR) (hc.add hc'))
        ((int_expr u e (hφ.sub hR) (hc.sub hc')).const_mul _),
        integral_const_mul,h₁,h₂,mul_zero,add_zero]

end Corner.Flatten
