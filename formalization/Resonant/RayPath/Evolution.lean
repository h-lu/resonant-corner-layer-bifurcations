module
public import Resonant.RayPath.Orbit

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

namespace Symbol.Valid
variable (h : A.Valid z)
include h

lemma trajectory_reg : ContDiffAt ℝ ∞ A.trajectory z := track_reg.contDiffAt.comp z h.reg

lemma length_reg : ContDiffAt ℝ ∞ A.length z := (duration_reg h.nz).comp z h.reg

lemma initial_reg : ContDiffAt ℝ ∞ A.initial z := by
  have hs : ContDiffAt ℝ ∞ A.start (A.argument z) :=
    (foot_reg h.nz).prodMk ((stretch_reg h.nz h.level h.dir).smul contDiffAt_fst.snd)
  exact hs.comp z h.reg

lemma phase_reg : ContDiffAt ℝ ∞ A.phase z :=
  h.length_reg.mul (contDiffAt_const.mul (contDiffAt_snd.norm_sq ℝ))

lemma evolution : A.trajectory z = const ℝ unitInterval (A.initial z) + A.length z • A.sweep z := by
  change const ℝ unitInterval (A.argument z).1 + (A.argument z).2 = _
  rw [← h.solves,update,← add_assoc,← map_add,add_sub_cancel]
  rfl

lemma first : A.trajectory z 0 = A.initial z := by
  rw [h.evolution]
  change A.initial z + A.length z • primitive _ _ 0 = _
  rw [PathCalc.primitive_zero,smul_zero,add_zero]

lemma last : (A.trajectory z 1).1 = z.1 := by
  rw [h.evolution]
  change (z.1 - A.length z • (A.sweep z 1).1) + A.length z • (A.sweep z 1).1 = _
  rw [sub_add_cancel]

lemma initial_level : A.H (A.trajectory z 0) = ‖z.2‖^2 := by
  rw [h.first,initial,start,scale,stretch,Real.sq_sqrt (div_nonneg (sq_nonneg _) h.level.le)]
  exact div_mul_cancel₀ _ h.level.ne'

lemma normal : ⟪(A.trajectory z 0).1,z.2⟫ = 0 := by
  rw [h.first,initial,start]
  change ⟪z.1 - A.duration (A.argument z) • (A.drift (A.argument z) 1).1,z.2⟫ = _
  rw [inner_sub_left,real_inner_smul_left,duration]
  exact sub_eq_zero.mpr (div_mul_cancel₀ _ h.nz).symm

lemma flow (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (path (A.trajectory z)) (A.length z • A.vector (path (A.trajectory z) t)) t := by
  nth_rw 1 [h.evolution]
  have he := PathCalc.time ht (post A.vector_reg (A.trajectory z))
  exact (he.const_smul (A.length z)).const_add (A.initial z)

end Symbol.Valid

end Corner.RayPath
