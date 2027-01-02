module
public import Resonant.Flatten.Test
public import Resonant.Flatten.Even

/-! From half-ball testing up to the flat face to the full reflected
divergence equation. The mass term is reflected without a sign change. -/
@[expose] public noncomputable section
namespace Corner.Flatten
open MeasureTheory Set Filter Topology Metric TopologicalSpace TauCeti Elliptic
open scoped RealInnerProductSpace ContDiff NNReal Distributions
set_option autoImplicit false
variable {N : ℕ} {e x y v : E N} {r : ℝ}
variable {T : E N → Form N} {V φ : Field N} {u : W (upper e r)} {w : W (B N r)}

def HalfEquation (T : E N → Form N) (V : Field N) (u : W (upper e r)) :=
  ∀ φ : Field N, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ ball 0 r →
    (∫ x in (upper e r : Set (E N)), term T V (W1p.value u) (W1p.gradient u) φ x) = 0

lemma gradient_pair (e : E N) (hφ : ContDiff ℝ 1 φ) (x) :
    gradient (φ + φ ∘ R e) x = gradient φ x + R e (gradient φ (R e x)) := by
  have a := (hφ.differentiable (by decide) x).hasFDerivAt
  have b := ((hφ.comp (R e).contDiff).differentiable (by decide) x).hasFDerivAt
  apply ext_inner_right ℝ
  intro v
  rw [inner_gradient_left,(a.add b).fderiv,add_apply,test_R e hφ,inner_add_left,
    reflect_inner,inner_gradient_left,inner_gradient_left]

lemma term_pair (he : ‖e‖ = 1) (T : E N → Form N) (V f : Field N) (g : E N → E N)
    (hφ : ContDiff ℝ 1 φ) (hx : 0 < height e x) :
    let F := term (reflected e T) (V ∘ fold e) (evenVal e f) (evenGrad e g) φ
    F x + F (R e x) = term T V f g (φ + φ ∘ R e) x := by
  have hh : height e (R e x) < 0 := by rw [height_R he]; exact neg_lt_zero.mpr hx
  simp only [term,reflected,paste_pos _ _ hx.le,paste_neg _ _ hh,Function.comp_apply,fold_even he,
    ev_R he,ev_pos _ hx.le,grad_pos _ hx.le,grad_R he _ hx,twist_apply,reflect_twice,
    gradient_pair e hφ,map_add,add_apply,Pi.add_apply,show fold e x = x from paste_pos id (R e) hx.le]
  ring

lemma even_equation (p : SmoothPatch e r T V) (hu : HalfEquation T V u) (hw : IsEvenExt u w) :
    Equation (field e T) (V ∘ fold e) w := by
  refine equation_of_test p.bounds w ?_
  intro φ
  obtain ⟨hi,ht⟩ := term_test p.bounds w hw.val hw.grad φ
  rw [op_field] at hi ht
  refine (ht.trans (split_int p.unit hi)).trans ?_
  have hφ := φ.contDiff.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)
  have hc := φ.hasCompactSupport
  have hc' : HasCompactSupport ((φ : Field N) ∘ R e) := hc.comp_homeomorph (R e).toHomeomorph
  refine Eq.trans ?_ (hu ((φ : Field N) + (φ : Field N) ∘ R e)
    (hφ.add (hφ.comp (R e).contDiff)) (hc.add hc') ((tsupport_add _ _).trans
      (union_subset φ.tsupport_subset (supp_R e φ.tsupport_subset))))
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (upper e r).isOpen.measurableSet] with x hx
  exact term_pair p.unit _ _ _ _ hφ (x := x) hx.2

end Corner.Flatten
