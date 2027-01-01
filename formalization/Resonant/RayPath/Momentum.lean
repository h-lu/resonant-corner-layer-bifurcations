module
public import Resonant.RayPath.Variation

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

namespace Symbol.Near
variable (h : A.Near z)
include h

lemma balance (v : E n) (a : unitInterval) :
    ⟪(A.trajectory z a).2,(A.accel z v a).1⟫ +
    ⟪A.force (A.trajectory z a),(A.change z v a).1⟫ = 0 := by
  have hd := (evalCLM ℝ (M := State n) a).hasFDerivAt.comp_hasDerivAt _ (h.valid.vary_field v)
  have hl : HasDerivAt (fun r => A.speed (A.trajectory (move z v r) a))
      (A.accel z v a).1 0 :=
    (ContinuousLinearMap.fst ℝ (E n) (E n)).hasFDerivAt.comp_hasDerivAt _ hd
  have hr : HasDerivAt (fun r => (A.trajectory (move z v r) a).2)
      (A.change z v a).2 0 :=
    (ContinuousLinearMap.snd ℝ (E n) (E n)).hasFDerivAt.comp_hasDerivAt _
      (h.valid.vary_track v a)
  have he := (hl.inner ℝ hr).congr_of_eventuallyEq (f₁ := fun _ => 2*‖z.2‖^2)
    ((h.moves v).mono fun r hh => by
      exact ((A.euler _ _).trans (congrArg (fun u => 2*u) (hh.energy a))).symm)
  have h₁ := he.unique (hasDerivAt_const (0:ℝ) _)
  rw [move_zero,h.stationary,real_inner_comm (A.trajectory z a).2,add_comm] at h₁
  exact h₁

lemma linear_flow (v : E n) (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (path (A.change z v))
      (A.length z • path (A.accel z v) t +
        A.lag z v • A.vector (path (A.trajectory z) t)) t := by
  rw [h.linear]
  exact (((PathCalc.time ht (A.accel z v)).const_smul (A.length z)).add
    ((PathCalc.time ht (post A.vector_reg (A.trajectory z))).const_smul (A.lag z v))).const_add
      (fderiv ℝ A.initial z (v,0))

def flux (A : Symbol n) (z : State n) (v : E n) (t : ℝ) :=
  ⟪(path (A.trajectory z) t).2,(path (A.change z v) t).1⟫

lemma flux_d (v : E n) (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (flux A z v) (A.lag z v*(2*‖z.2‖^2)) t := by
  have hd := ((ContinuousLinearMap.snd ℝ (E n) (E n)).hasFDerivAt.comp_hasDerivAt _
    (h.valid.flow ht)).inner ℝ
      ((ContinuousLinearMap.fst ℝ (E n) (E n)).hasFDerivAt.comp_hasDerivAt _ (h.linear_flow v ht))
  apply hd.congr_deriv
  let a : unitInterval := ⟨t,Ioo_subset_Icc_self ht⟩
  simp only [Function.comp_apply,PathCalc.on_interval _ (Ioo_subset_Icc_self ht)]
  change ⟪(A.trajectory z a).2,A.length z • (A.accel z v a).1 +
    A.lag z v • A.speed (A.trajectory z a)⟫ +
    ⟪A.length z • A.force (A.trajectory z a),(A.change z v a).1⟫ = _
  rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,real_inner_smul_left]
  have he : ⟪(A.trajectory z a).2,A.speed (A.trajectory z a)⟫ = 2*‖z.2‖^2 := by
    rw [real_inner_comm,← h.valid.energy a]
    exact A.euler _ _
  rw [he]
  linarith only [congrArg (fun r => A.length z*r) (h.balance v a)]

end Symbol.Near

end Corner.RayPath
