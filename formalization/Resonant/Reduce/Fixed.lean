module
public import Resonant.Reduce.Clip

@[expose] public noncomputable section
namespace Corner.Reduce
open Set Filter MeasureTheory Topology Metric TopologicalSpace TauCeti Physical Nonlinear Folds
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N k m : ℕ} {B : Base N} {x y : E N} {f g φ : Field N} {u v w z p q : X B}
    {h a b c μ : ℝ} {U : Family N}

variable {A : Resolution B h f} {I : Set ℝ} {ξ η : E k}



lemma emb_bound {c : ℝ} (hle : ∀ x : B.d.closed, |v x| ≤ c * |u x|) :
    ‖emb B v‖ ≤ c*‖emb B u‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [emb_eq v,emb_eq u,ae_restrict_mem B.ok.isOpen.measurableSet] with x hv hu hx
  rw [hv,hu,extn_eq v (subset_closure hx),extn_eq u (subset_closure hx),
    Real.norm_eq_abs,Real.norm_eq_abs]
  exact hle _

lemma emb_mul (u v : X B) : ‖emb B (u*v)‖ ≤ ‖u‖*‖emb B v‖ := by
  apply emb_bound
  intro x
  rw [ContinuousMap.mul_apply,abs_mul]
  exact mul_le_mul_of_nonneg_right ((Real.norm_eq_abs _).symm.le.trans
    (u.norm_coe_le_norm _)) (abs_nonneg _)

def nonlinear (ha : 0 < a) (u : X B) : X B :=
  ⟨clippedSquare (a/4) ∘ u,(clip_c1 (by positivity)).continuous.comp u.continuous⟩

lemma nonlinear_apply (ha : 0 < a) (u : X B) (x : B.d.closed) :
    nonlinear ha u x = clippedSquare (a/4) (u x) := rfl

lemma nonlinear_bound (ha : 0 < a) (u v : X B) (x : B.d.closed) :
    |(nonlinear ha u - nonlinear ha v) x| ≤ (a/2)*|(u-v) x| := by
  rw [show a/2 = 2*(a/4) by ring]
  exact clip_lipschitz (by positivity) _ _

lemma nonlinear_lip (ha : 0 < a) (u v : X B) :
    ‖nonlinear ha u - nonlinear ha v‖ ≤ a/2 * ‖u-v‖ := by
  rw [ContinuousMap.norm_le _ (by positivity)]
  intro x
  rw [Real.norm_eq_abs]
  refine (nonlinear_bound ha u v x).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [← Real.norm_eq_abs]
  exact ContinuousMap.norm_coe_le_norm _ _

lemma nonlinear_eq (ha : 0 < a) (hu : ‖u‖ < a/4) : nonlinear ha u = u^2 := by
  ext x
  have hl : |u x| ≤ a/4 := (Real.norm_eq_abs _).symm.le.trans ((u.norm_coe_le_norm _).trans hu.le)
  simp [nonlinear_apply,clippedSquare,hl]

namespace Part
variable (T : Part A (Icc (-a) a) k) (ha : 0 < a)

def step (p : X B) (ξ : E k) (ha : 0 < a) (v : X B) :=
  T.put ξ - T.inv ha (p + nonlinear ha v)

lemma step_sub (p : X B) (ξ : E k) (u v : X B) :
    T.step p ξ ha u - T.step p ξ ha v = T.inv ha (nonlinear ha v - nonlinear ha u) := by
  rw [step,step,sub_sub_sub_cancel_left,← map_sub,add_sub_add_left_eq_sub]

lemma fixed (p : X B) (ξ : E k) : ∃! v, T.step p ξ ha v = v := by
  apply mixed_fixed (a := a/2) (T.compact ha)
  · intro u v
    exact ⟨_,by rw [norm_sub_rev u]; exact nonlinear_lip ha v u,T.step_sub ha p ξ u v⟩
  intro u v
  rw [T.step_sub]
  have hh := T.sharp ha (nonlinear ha v - nonlinear ha u)
  have hk := hh.trans (emb_bound (nonlinear_bound ha v u))
  rw [map_sub (emb B) v u,norm_sub_rev,← map_sub] at hk
  apply le_of_mul_le_mul_left _ ha
  linarith

def branch (p : X B) (ξ : E k) (ha : 0 < a) := (T.fixed ha p ξ).choose

lemma branch_eq (p : X B) (ξ : E k) :
    T.branch p ξ ha = T.put ξ - T.inv ha (p + nonlinear ha (T.branch p ξ ha)) :=
  (T.fixed ha p ξ).choose_spec.1.symm

lemma branch_get (p : X B) (ξ : E k) : T.get (T.branch p ξ ha) = ξ := by
  rw [branch_eq,map_sub,T.orth,get_put,sub_zero]

lemma branch_acts (p : X B) (ξ : E k) :
    Acts h A.base (T.branch p ξ ha) (T.image ξ - T.rest (p + nonlinear ha (T.branch p ξ ha))) := by
  have he := (T.acts ξ).sub (T.solves ha (p + nonlinear ha (T.branch p ξ ha)))
  rwa [← T.branch_eq] at he

end Part


end Corner.Reduce

