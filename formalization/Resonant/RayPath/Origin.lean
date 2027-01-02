module
public import Resonant.RayPath.Shooting

@[expose] public noncomputable section
namespace Corner.RayPath
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 490000
open PathCalc (Arc path primitive post)
variable {n : ℕ} {x p y q v w : E n} {r t : ℝ} {z : E n × E n}
variable {A : Symbol n}
open ContinuousLinearMap (const)
open ContinuousMap (evalCLM)

namespace Symbol
variable (A : Symbol n)

lemma drift_center (p : E n) : A.drift ((0,p),0) 1 = A.vector (0,p) := by
  rw [drift,PathCalc.primitive_apply]
  have he : path (post A.vector_reg (track ((0,p),0))) = fun _ => A.vector (0,p) := by
    funext r
    change A.vector ((0,p) + (0:State n)) = _
    rw [add_zero]
  rw [he,intervalIntegral.integral_const]
  simp

lemma den_center (hp : p ≠ 0) : 0 < A.den ((0,p),0) := by
  rw [den,drift_center]
  change 0 < ⟪A.speed (0,p),p⟫
  rw [euler,origin]
  exact mul_pos two_pos (sq_pos_of_pos (norm_pos_iff.mpr hp))

@[simp] lemma time_zero (p : E n) (u : Orbit n) : A.duration ((0,p),u) = 0 := by
  simp [duration]

lemma level_zero (p : E n) (u : Orbit n) : A.level ((0,p),u) = ‖p‖^2 := by
  simp [level,foot,origin]

lemma stretch_zero (hp : p ≠ 0) (u : Orbit n) : A.stretch ((0,p),u) = 1 := by
  simp [stretch,level_zero,div_self (sq_pos_of_pos (norm_pos_iff.mpr hp)).ne']

lemma update_zero (hp : p ≠ 0) (u : Orbit n) : A.update ((0,p),u) = 0 := by
  simp [update,start,foot,A.stretch_zero hp]
  exact zero_smul ℝ (A.drift ((0,p),u))

end Symbol

end Corner.RayPath
