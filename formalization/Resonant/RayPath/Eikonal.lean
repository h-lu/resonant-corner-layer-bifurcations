module
public import Resonant.RayPath.Momentum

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
variable {u : Orbit n} {b : Args n} {a : unitInterval}

def spatial (S : State n → ℝ) (z : State n) :=
  (InnerProductSpace.toDual ℝ (E n)).symm
    ((fderiv ℝ S z).comp (ContinuousLinearMap.inl ℝ _ _))

lemma spatial_eval (S : State n → ℝ) (z : State n) (v : E n) :
    ⟪spatial S z,v⟫ = fderiv ℝ S z (v,0) := by
  rw [spatial,InnerProductSpace.toDual_symm_apply]
  rfl

lemma spatial_reg {S : State n → ℝ} (h : ContDiff ℝ ∞ S) :
    ContDiff ℝ ∞ (spatial S) :=
  (InnerProductSpace.toDual ℝ (E n)).symm.toContinuousLinearEquiv.contDiff.comp
    ((PathCalc.derivative h).clm_comp contDiff_const)

namespace Symbol.Near
variable (h : A.Near z)
include h

lemma differential (v : E n) :
    fderiv ℝ A.phase z (v,0) = A.lag z v*(2*‖z.2‖^2) :=
  (vary h.valid.phase_reg v).unique ((vary h.valid.length_reg v).mul_const (2*‖z.2‖^2))

lemma momentum : spatial A.phase z = (A.trajectory z 1).2 := by
  apply ext_inner_right ℝ
  intro v
  have hc : Continuous (flux A z v) :=
    (PathCalc.path_cont _).snd.inner (PathCalc.path_cont _).fst
  have he := affinely hc (fun t ht => h.flux_d v ht) 1
  change flux A z v 1 = flux A z v 0 + 1*(A.lag z v*(2*‖z.2‖^2)) at he
  have hi (a : unitInterval) :
      flux A z v a = ⟪(A.trajectory z a).2,(A.change z v a).1⟫ := by
    rw [flux,PathCalc.on_interval _ a.2,PathCalc.on_interval _ a.2]
  rw [show (1:ℝ) = ((1:unitInterval):ℝ) from rfl,show (0:ℝ) = ((0:unitInterval):ℝ) from rfl,
    hi,hi,h.perpendicular,h.endpoint,zero_add] at he
  rw [spatial_eval,h.differential]
  exact (one_mul _).symm.trans he.symm

theorem eikonal : A.H (z.1,spatial A.phase z) = ‖z.2‖^2 := by
  rw [h.momentum]
  exact (congrArg A.H (show (z.1,(A.trajectory z 1).2) = A.trajectory z 1 from
    Prod.ext h.valid.last.symm rfl)).trans (h.valid.energy 1)

end Symbol.Near

end Corner.RayPath
