module
public import Resonant.WavePhase.Regular

@[expose] public noncomputable section
namespace Corner.WavePhase
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 480000
open RayPath (State spatial Symbol)
variable {n m : ℕ} {x y p q v w : E n} {r t h C : ℝ} {z : State n} {A : Symbol n}
open PathCalc (Arc path primitive post)
variable {F : Phase A}
variable {b : Chord n} {u : E n × E n}

namespace Phase.Good
variable (H : F.Good u)
include H

lemma contraction (q : E n) :
    ContractingWith (⟨1/2,by norm_num⟩:ℝ≥0) (fun p => p - F.mixed (u,p) + q) := by
  have hd (p) : HasFDerivAt (fun p => p - F.mixed (u,p) + q)
      (ContinuousLinearMap.id ℝ (E n) - F.jacobian (u,p)) p :=
    ((hasFDerivAt_id p).sub (F.diff u p)).add_const q
  refine ⟨show (1:ℝ)/2 < 1 by norm_num, lipschitzWith_of_nnNorm_fderiv_le (fun p => (hd p).differentiableAt) ?_⟩
  intro p
  rw [(hd p).fderiv]
  exact (H p).1.le

lemma injective : Function.Injective (fun p => F.mixed (u,p)) := by
  intro p q he
  apply (H.contraction (F.mixed (u,p))).fixedPoint_unique'
  · exact sub_add_cancel ..
  change q - F.mixed (u,q) + F.mixed (u,p) = q
  rw [show F.mixed (u,p) = F.mixed (u,q) from he,sub_add_cancel]

lemma onto : Function.Surjective (fun p => F.mixed (u,p)) := by
  intro q
  let f (p) := p - F.mixed (u,p) + q
  let p := (H.contraction q).fixedPoint f
  have he : p - F.mixed (u,p) + q = p := (H.contraction q).fixedPoint_isFixedPt
  exact ⟨p,by change F.mixed (u,p) = q; rw [sub_add_eq_add_sub,sub_eq_iff_eq_add] at he
              exact (add_left_cancel he).symm⟩

lemma image : (fun p => F.mixed (u,p)) '' closedBall (0:E n) 4 = closedBall 0 4 := by
  ext p
  obtain ⟨q,rfl⟩ := H.onto p
  rw [H.injective.mem_set_image]
  by_cases hq : 3 ≤ ‖q‖
  · exact iff_of_eq (congrArg (fun p => p ∈ closedBall (0:E n) 4) (F.outer u.1 u.2 hq).symm)
  have hh (z : E n) (hz : ¬3 ≤ ‖z‖) : z ∈ closedBall (0:E n) 4 :=
    mem_closedBall.mpr (by rw [dist_zero_right]; linarith)
  refine iff_of_true (hh _ hq) (hh _ fun h => hq ?_)
  have he := H.injective (a₁ := F.mixed (u,q)) (a₂ := q) (F.outer u.1 u.2 h)
  rwa [← he]

lemma change {D : Set (E n)} (hd : MeasurableSet D) (f : E n → ℝ) :
    (∫ q in (fun p => F.mixed (u,p)) '' D, f q) =
    ∫ p in D, F.det (u,p) * f (F.mixed (u,p)) := by
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hd
    (fun p _ => (F.diff u p).hasFDerivWithinAt) H.injective.injOn]
  refine setIntegral_congr_fun hd fun p _ => ?_
  exact congrArg (fun d => d * f (F.mixed (u,p))) (abs_of_pos (H p).2.2)

end Phase.Good

end Corner.WavePhase
