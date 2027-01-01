module
public import Resonant.PathCalc.Composition

@[expose] public noncomputable section
namespace Corner.PathCalc
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 440000
variable {T X Y Z : Type} [TopologicalSpace T] [CompactSpace T]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] {f : X → Y} {n m : ℕ}

lemma diff (hf : ContDiff ℝ ∞ f) (u : C(T,X)) :
    HasFDerivAt (post hf) (lift T X Y (post (derivative hf) u)) u := by
  rw [hasFDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨r,hr,h⟩ := Metric.continuousAt_iff.mp
    ((cont (T := T) (derivative hf)).continuousAt (x := u)) ε hε
  filter_upwards [ball_mem_nhds u hr] with v hv
  refine (ContinuousMap.norm_le _ (mul_nonneg hε.le (norm_nonneg (v-u)))).mpr fun t => ?_
  let L := ContinuousMap.evalCLM ℝ (M := X) t
  let g (w : C(T,X)) := f (w t) - fderiv ℝ f (u t) (w t)
  let D (w : C(T,X)) := (fderiv ℝ f (w t) - fderiv ℝ f (u t)).comp L
  have hd (w : C(T,X)) : HasFDerivAt g (D w) w := by
    exact (((hf.differentiable (by simp) (w t)).hasFDerivAt.sub
      (fderiv ℝ f (u t)).hasFDerivAt).comp w L.hasFDerivAt)
  have hb (w) (hw : w ∈ ball u r) : ‖D w‖ ≤ ε := by
    have ha := (post (derivative hf) w - post (derivative hf) u).norm_coe_le_norm t
    have ht := h (show dist w u < r from hw)
    rw [dist_eq_norm] at ht
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul (ha.trans ht.le) (eval_bound t) (norm_nonneg _) hε.le).trans_eq (mul_one _))
  have he := (convex_ball u r).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun w _ => (hd w).hasFDerivWithinAt) hb (mem_ball_self hr) hv
  change ‖f (v t) - f (u t) - fderiv ℝ f (u t) (v t - u t)‖ ≤ _
  rw [map_sub,sub_sub_sub_comm]
  exact he

lemma smooth_nat (hf : ContDiff ℝ ∞ f) (n : ℕ) : ContDiff ℝ n (post (T := T) hf) := by
  induction n generalizing X Y with
  | zero => simpa using cont (T := T) hf
  | succ n ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv]
    refine ⟨fun u => (diff hf u).differentiableAt,by simp,?_⟩
    rw [show fderiv ℝ (post (T := T) hf) = lift T X Y ∘ post (derivative hf) from
      funext fun u => (diff hf u).fderiv]
    exact (lift T X Y).contDiff.comp (ih (derivative hf))

theorem smooth (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (post (T := T) hf) :=
  contDiff_infty.mpr (smooth_nat hf)

end Corner.PathCalc
