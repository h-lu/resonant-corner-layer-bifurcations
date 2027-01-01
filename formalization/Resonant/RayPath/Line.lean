module
public import Resonant.RayPath.Energy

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

def move (z : State n) (v : E n) (r : ℝ) : State n := (z.1+r • v,z.2)

@[simp] lemma move_zero (z : State n) (v : E n) : move z v 0 = z := by simp [move]

lemma move_diff (z : State n) (v : E n) : HasDerivAt (move z v) (v,0) 0 := by
  have hm := (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add z.1).prodMk
    (hasDerivAt_const (0:ℝ) z.2)
  simp at hm
  exact hm

lemma vary {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : State n → Y}
    (hf : ContDiffAt ℝ ∞ f z) (v : E n) :
    HasDerivAt (fun r => f (move z v r)) (fderiv ℝ f z (v,0)) 0 := by
  have hh : ContDiffAt ℝ ∞ f (move z v 0) := by simpa
  simpa only [Function.comp_def,move_zero] using
    (hh.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt _ (move_diff z v)

namespace Symbol

def change (A : Symbol n) (z : State n) (v : E n) :=
  fderiv ℝ A.trajectory z (v,0)

def accel (A : Symbol n) (z : State n) (v : E n) : Orbit n :=
  PathCalc.lift _ _ _ (post (PathCalc.derivative A.vector_reg) (A.trajectory z)) (A.change z v)

def lag (A : Symbol n) (z : State n) (v : E n) := fderiv ℝ A.length z (v,0)

def Near (A : Symbol n) (z : State n) := ∀ᶠ w in 𝓝 z, A.Valid w

lemma Valid.vary_track (h : A.Valid z) (v : E n) (a : unitInterval) :
    HasDerivAt (fun r => A.trajectory (move z v r) a) (A.change z v a) 0 :=
  (evalCLM ℝ (M := State n) a).hasFDerivAt.comp_hasDerivAt _ (vary h.trajectory_reg v)

lemma Valid.vary_field (h : A.Valid z) (v : E n) :
    HasDerivAt (fun r => post A.vector_reg (A.trajectory (move z v r))) (A.accel z v) 0 := by
  have he := (PathCalc.diff A.vector_reg (A.trajectory (move z v 0))).comp_hasDerivAt _
    (vary h.trajectory_reg v)
  rw [move_zero] at he
  exact he

lemma Valid.vary_sweep (h : A.Valid z) (v : E n) :
    HasDerivAt (fun r => A.sweep (move z v r)) (primitive (State n) (A.accel z v)) 0 :=
  (primitive (State n)).hasFDerivAt.comp_hasDerivAt _ (h.vary_field v)

lemma Near.valid (h : A.Near z) : A.Valid z := h.self_of_nhds

lemma Near.moves (h : A.Near z) (v : E n) :
    ∀ᶠ r in 𝓝 (0:ℝ), A.Valid (move z v r) := by
  have ht := (move_diff z v).continuousAt.tendsto
  rw [move_zero] at ht
  exact ht.eventually h

end Symbol

end Corner.RayPath
