module
public import Resonant.WavePhase.Identity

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

namespace Phase
variable (F : Phase A)

lemma det_reg : ContDiff ℝ ∞ F.det :=
  (SurfacePDE.det_smooth n).comp F.jac_reg

lemma det_center (p : E n) : F.det ((0,0),p) = 1 := by
  rw [det,jac_center]
  exact LinearMap.det_id

lemma det_outer (hp : 3 < ‖b.2‖) : F.det b = 1 := by
  rw [det,jac_outer F hp]
  exact LinearMap.det_id

lemma diff (u : E n × E n) (p : E n) :
    HasFDerivAt (fun q => F.mixed (u,q)) (F.jacobian (u,p)) p :=
  ((F.mixed_reg.comp (contDiff_const (c := u) |>.prodMk contDiff_id)).differentiable
    (by simp) p).hasFDerivAt

def Good (u : E n × E n) := ∀ p : E n,
  ‖ContinuousLinearMap.id ℝ (E n)-F.jacobian (u,p)‖ < 1/2 ∧
    (F.jacobian (u,p)).IsInvertible ∧ 0 < F.det (u,p)

lemma good : ∀ᶠ u in 𝓝 ((0,0) : E n × E n), F.Good u := by
  have hi : (ContinuousLinearMap.id ℝ (E n)).IsInvertible := ⟨.refl ℝ _,rfl⟩
  have he : ∀ᶠ u in 𝓝 ((0,0) : E n × E n), ∀ p ∈ closedBall (0:E n) 3,
      ‖ContinuousLinearMap.id ℝ (E n)-F.jacobian (u,p)‖ < 1/2 ∧
      (F.jacobian (u,p)).IsInvertible ∧ 0 < F.det (u,p) := by
    apply (isCompact_closedBall ..).eventually_forall_of_forall_eventually
    intro p _
    have hh := F.jac_reg.continuous.continuousAt (x := ((0,0),p))
    refine ((continuousAt_const.sub hh).norm.eventually (gt_mem_nhds ?_)).and
      ((hh.eventually (ContinuousLinearMap.IsInvertible.eventually_nhds ?_)).and
        (F.det_reg.continuous.continuousAt.eventually (lt_mem_nhds ?_)))
    · simp [jac_center]
    · rw [jac_center]; exact hi
    rw [det_center]; exact one_pos
  filter_upwards [he] with u hu p
  by_cases hp : ‖p‖ ≤ 3
  · exact hu _ (mem_closedBall.mpr (by simpa))
  have h : 3 < ‖(u,p).2‖ := lt_of_not_ge hp
  rw [F.jac_outer h,F.det_outer h,sub_self,norm_zero]
  exact ⟨by norm_num,hi,one_pos⟩

end Phase

end Corner.WavePhase
