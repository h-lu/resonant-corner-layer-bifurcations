module
public import Resonant.Orbit.Uniform

@[expose] public noncomputable section
namespace Corner.Orbit
open Set Filter Topology MeasureTheory
open scoped ContDiff Classical ComplexConjugate InnerProductSpace BoundedContinuousFunction
set_option autoImplicit false
set_option maxHeartbeats 350000
variable {E X Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] 
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable {F : E → X → Y} {u v : E} {x : X} {c : ℝ}


def evaluate (G : X →ᵇ (E →L[ℝ] Y)) : E →L[ℝ] (X →ᵇ Y) := by
  let B : E →ₗ[ℝ] (X →ᵇ Y) :=
    { toFun := fun z => (ContinuousLinearMap.apply ℝ Y z).compLeftContinuousBounded X G
      map_add' := fun a b => by ext x; exact map_add (G x) a b
      map_smul' := fun c a => by ext x; exact map_smul (G x) c a }
  refine B.mkContinuous ‖G‖ (fun z => ?_)
  apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
  intro x
  exact ((G x).le_opNorm z).trans (mul_le_mul_of_nonneg_right (G.norm_coe_le_norm x) (norm_nonneg _))

def swapMap : (X →ᵇ (E →L[ℝ] Y)) →L[ℝ] E →L[ℝ] (X →ᵇ Y) := by
  let B : (X →ᵇ (E →L[ℝ] Y)) →ₗ[ℝ] E →L[ℝ] (X →ᵇ Y) :=
    { toFun := evaluate
      map_add' := fun a b => by ext z x; rfl
      map_smul' := fun c a => by ext z x; rfl }
  refine LinearMap.mkContinuous (E := X →ᵇ (E →L[ℝ] Y)) (F := E →L[ℝ] (X →ᵇ Y)) B 1 fun G => ?_
  rw [one_mul]
  refine (B G).opNorm_le_bound (norm_nonneg G) fun z => ?_
  apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
  intro x
  exact ((G x).le_opNorm z).trans (mul_le_mul_of_nonneg_right (G.norm_coe_le_norm x) (norm_nonneg _))

omit [NormedSpace ℝ X] in
lemma swapMap_apply (G : X →ᵇ (E →L[ℝ] Y)) (v : E) (x : X) : swapMap G v x = G x v := rfl

lemma Uniform.hasDiff (hF : Uniform F) (u : E) :
    HasFDerivAt hF.bcf (swapMap (hF.step.bcf u)) u := by
  rw [hasFDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro c hc
  have ht := hF.step.continuous.continuousAt (x := u)
  obtain ⟨δ,hδ,h⟩ := Metric.mem_nhds_iff.mp (ht (Metric.ball_mem_nhds _ hc))
  filter_upwards [Metric.ball_mem_nhds u hδ] with v hv
  apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
  intro x
  refine (convex_ball u δ).norm_image_sub_le_of_norm_fderiv_le'
    (C := c) (φ := next F u x) (fun t _ => (hF.pt x).differentiable (by simp) t)
    (fun t ht => ?_) (Metric.mem_ball_self hδ) hv
  have hh : dist (hF.step.bcf t) (hF.step.bcf u) < c := h ht
  rw [dist_eq_norm] at hh
  exact ((hF.step.bcf t - hF.step.bcf u).norm_coe_le_norm x).trans hh.le

lemma Uniform.contDiff_nat (hF : Uniform F) (n : ℕ) : ContDiff ℝ n hF.bcf := by
  induction n generalizing Y with
  | zero => simpa using hF.continuous
  | succ n ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv]
    refine ⟨fun u => (hF.hasDiff u).differentiableAt,by simp,?_⟩
    rw [show fderiv ℝ hF.bcf = swapMap ∘ hF.step.bcf from funext fun u => (hF.hasDiff u).fderiv]
    exact swapMap.contDiff.comp (ih hF.step)

lemma Uniform.contDiff (hF : Uniform F) : ContDiff ℝ ∞ hF.bcf :=
  contDiff_infty.mpr hF.contDiff_nat


end Corner.Orbit
