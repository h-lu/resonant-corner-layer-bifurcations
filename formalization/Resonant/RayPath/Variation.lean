module
public import Resonant.RayPath.Line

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

lemma endpoint (v : E n) : (A.change z v 1).1 = v := by
  have hm : HasDerivAt (fun r : ℝ => z.1 + r • v) (A.change z v 1).1 0 :=
    ((ContinuousLinearMap.fst ℝ (E n) (E n)).hasFDerivAt.comp_hasDerivAt _ (h.valid.vary_track v 1)).congr_of_eventuallyEq ((h.moves v).mono fun _ hr => hr.last.symm)
  simpa using hm.unique (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add z.1)

lemma perpendicular (v : E n) : ⟪(A.trajectory z 0).2,(A.change z v 0).1⟫ = 0 := by
  have hm := ((ContinuousLinearMap.fst ℝ (E n) (E n)).hasFDerivAt.comp_hasDerivAt _ (h.valid.vary_track v 0)).inner ℝ (hasDerivAt_const (0:ℝ) z.2)
  have hn := hm.congr_of_eventuallyEq (f₁ := fun _ => 0)
    ((h.moves v).mono fun _ hr => hr.normal.symm)
  have he := hn.unique (hasDerivAt_const (0:ℝ) (0:ℝ))
  simp only [inner_zero_right,zero_add] at he
  rw [h.valid.first,initial,start,real_inner_smul_left,real_inner_comm]
  exact mul_eq_zero_of_right _ he

lemma stationary (v : E n) (a : unitInterval) :
    ⟪A.speed (A.trajectory z a),(A.change z v a).2⟫ =
    ⟪A.force (A.trajectory z a),(A.change z v a).1⟫ := by
  have hd := (A.reg.differentiable (by simp) (A.trajectory (move z v 0) a)).hasFDerivAt.comp_hasDerivAt
    _ (h.valid.vary_track v a)
  have he : HasDerivAt (fun _ => ‖z.2‖^2) _ (0:ℝ) :=
    hd.congr_of_eventuallyEq ((h.moves v).mono fun _ hr => (hr.energy a).symm)
  have hx := he.unique (hasDerivAt_const (0:ℝ) _)
  rw [move_zero] at hx
  exact sub_eq_zero.mp ((A.variation (A.trajectory z a) (A.change z v a).1
    (A.change z v a).2).symm.trans hx)

lemma linear (v : E n) : A.change z v =
    const ℝ unitInterval (fderiv ℝ A.initial z (v,0)) +
    (A.length z • primitive (State n) (A.accel z v) + A.lag z v • A.sweep z) := by
  have hi := (const ℝ (M := State n) unitInterval).hasFDerivAt.comp_hasDerivAt _
    (vary h.valid.initial_reg v)
  have hm := (vary h.valid.length_reg v).smul (h.valid.vary_sweep v)
  have he := (hi.add hm).congr_of_eventuallyEq (f₁ := fun r => A.trajectory (move z v r))
    ((h.moves v).mono fun _ hr => hr.evolution)
  rw [move_zero] at he
  exact (vary h.valid.trajectory_reg v).unique he

end Symbol.Near

end Corner.RayPath
