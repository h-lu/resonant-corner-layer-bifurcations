module
public import Resonant.PathCalc.Branch

@[expose] public noncomputable section
namespace Corner.RayPath
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 490000
open PathCalc (Arc path primitive post)
variable {n : ℕ} {x p y q v w : E n} {r t : ℝ} {z : E n × E n}

abbrev State (n : ℕ) := E n × E n

structure Symbol (n : ℕ) where
  H : State n → ℝ
  reg : ContDiff ℝ ∞ H
  origin : ∀ p, H (0,p) = ‖p‖^2
  scale : ∀ x p (c : ℝ), H (x,c • p) = c^2 * H (x,p)

namespace Symbol
variable (A : Symbol n)

def speed (z : State n) : E n :=
  (InnerProductSpace.toDual ℝ (E n)).symm
    ((fderiv ℝ A.H z).comp (ContinuousLinearMap.inr ℝ _ _))

def force (z : State n) : E n :=
  -(InnerProductSpace.toDual ℝ (E n)).symm
    ((fderiv ℝ A.H z).comp (ContinuousLinearMap.inl ℝ _ _))

lemma speed_reg : ContDiff ℝ ∞ A.speed :=
  (InnerProductSpace.toDual ℝ (E n)).symm.toContinuousLinearEquiv.contDiff.comp
    ((PathCalc.derivative A.reg).clm_comp contDiff_const)

lemma force_reg : ContDiff ℝ ∞ A.force :=
  ((InnerProductSpace.toDual ℝ (E n)).symm.toContinuousLinearEquiv.contDiff.comp
    ((PathCalc.derivative A.reg).clm_comp contDiff_const)).neg

lemma speed_eval (z : State n) (v : E n) :
    ⟪A.speed z,v⟫ = fderiv ℝ A.H z (0,v) := by
  rw [speed,InnerProductSpace.toDual_symm_apply]
  rfl

lemma force_eval (z : State n) (v : E n) :
    ⟪A.force z,v⟫ = -fderiv ℝ A.H z (v,0) := by
  rw [force,inner_neg_left,InnerProductSpace.toDual_symm_apply]
  rfl

lemma variation (z : State n) (v w : E n) :
    fderiv ℝ A.H z (v,w) = ⟪A.speed z,w⟫ - ⟪A.force z,v⟫ := by
  rw [speed_eval,force_eval,sub_neg_eq_add,← map_add]
  simp

lemma euler (x p : E n) : ⟪A.speed (x,p),p⟫ = 2*A.H (x,p) := by
  have hd : HasDerivAt (fun t : ℝ => (x,t • p)) (0,p) 1 := by
    simpa using (hasDerivAt_const (1:ℝ) x).prodMk ((hasDerivAt_id' (1:ℝ)).smul_const p)
  have he := (A.reg.differentiable (by simp) (x,(1:ℝ) • p)).hasFDerivAt.comp_hasDerivAt
    1 hd
  have hu : HasDerivAt (fun t : ℝ => t^2 * A.H (x,p)) _ 1 :=
    he.congr_of_eventuallyEq (Eventually.of_forall fun t => (A.scale _ _ t).symm)
  have hh := hu.unique (((hasDerivAt_id' (1:ℝ)).pow 2).mul_const (A.H (x,p)))
  rw [A.speed_eval]
  simpa using hh

end Symbol

end Corner.RayPath
