module
public import Resonant.Reduce.Bijection
public import Resonant.Folds.Chart

@[expose] public noncomputable section
namespace Corner.Reduce
open Set Filter MeasureTheory Topology Metric TopologicalSpace TauCeti Physical Nonlinear Folds
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N k m : ℕ} {B : Base N} {x y : E N} {f g φ : Field N} {u v w z p q : X B}
    {h a b c μ : ℝ} {U : Family N}

variable {A : Resolution B h f} {I : Set ℝ} {ξ η : E k}



lemma invert_local {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {F : Y → Y} {v : Y} (hf : ContDiffAt ℝ ω F v)
    (hi : (fderiv ℝ F v).IsInvertible) :
    ∃ G : Y → Y, G (F v) = v ∧ ContDiffAt ℝ ω G (F v) ∧
      (∀ᶠ y in 𝓝 (F v), F (G y) = y) ∧ ∀ᶠ y in 𝓝 v, G (F y) = y := by
  obtain ⟨T,hT⟩ := hi
  have hd : HasFDerivAt F (T : Y →L[ℝ] Y) v := by
    rw [hT]
    exact (hf.differentiableAt (by simp)).hasFDerivAt
  have hk : (ω : ℕ∞ω) ≠ 0 := by simp
  have h := hf.hasStrictFDerivAt hd hk
  exact ⟨_,h.localInverse_apply_image,hf.to_localInverse hd hk,
    h.eventually_right_inverse,h.eventually_left_inverse⟩

def twice (w : X B) : X B →L[ℝ] X B := (2:ℝ) • ContinuousLinearMap.mul ℝ _ w
lemma twice_apply (w u : X B) : twice w u = (2:ℝ) • (w*u) := rfl
lemma twice_small (_ha : 0 < a) (hw : ‖w‖ < a/4) (v : X B) :
    ‖emb B (twice w v)‖ ≤ a/2 * ‖emb B v‖ := by
  rw [twice_apply,map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<2)]
  refine (mul_le_mul_of_nonneg_left (emb_mul w v) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)

lemma d_square {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {F : Y → X B} {F' : Y →L[ℝ] X B} {x : Y} (hF : HasFDerivAt F F' x) :
    HasFDerivAt (fun z => F z ^ 2) ((twice (F x)).comp F') x := by
  have h := hF.mul hF
  have he : (F x • F' + F x • F') = (twice (F x)).comp F' := by
    apply ContinuousLinearMap.ext
    intro y
    rw [add_apply,smul_apply,ContinuousLinearMap.comp_apply,twice_apply]
    change F x * F' y + F x * F' y = _
    simp [two_smul]
  rw [he] at h
  simpa only [pow_two,Pi.mul_def] using h

namespace Part
variable (T : Part A (Icc (-a) a) k) (ha : 0 < a)

lemma linear_zero (hw : ‖w‖ < a/4) (hz : v + T.inv ha (twice w v) = 0) : v = 0 := by
  have hl := (T.sharp ha _).trans (twice_small ha hw v)
  rw [show T.inv ha (twice w v) = -v from eq_neg_of_add_eq_zero_right hz,
    map_neg,norm_neg] at hl
  have hi : ‖emb B v‖ ≤ 0 := le_of_mul_le_mul_left (by linarith) ha
  exact emb_inj B ((norm_eq_zero.mp (le_antisymm hi (norm_nonneg _))).trans (map_zero _).symm)

def chart (v : X B) (p : X B) (ha : 0 < a) := v + T.inv ha (p + v^2)

lemma chart_diff (p : X B) (hw : ‖w‖ < a/4) :
    (fderiv ℝ (fun v => T.chart v p ha) w).IsInvertible := by
  have hf := (hasFDerivAt_id (𝕜 := ℝ) w).add ((T.inv ha).hasFDerivAt.comp w
    ((d_square (hasFDerivAt_id (𝕜 := ℝ) w)).const_add p))
  have he : HasFDerivAt (fun v => T.chart v p ha)
      (ContinuousLinearMap.id ℝ _ + (T.inv ha).comp (twice w)) w := hf
  rw [he.fderiv]
  refine fredholm0 one_pos ?_ (fun v hv => T.linear_zero ha hw hv)
  simp only [add_apply,ContinuousLinearMap.id_apply,one_smul,add_sub_cancel_left]
  exact (T.compact ha).comp_clm (twice w)

end Part


end Corner.Reduce

