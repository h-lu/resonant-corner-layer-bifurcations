module
public import Resonant.WaveDecay.Step

@[expose] public noncomputable section
namespace Corner.WaveDecay
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 480000
open RayPath (State spatial Symbol)
variable {n m : ℕ} {x y p q v w : E n} {r t h C : ℝ} {z : State n} {A : Symbol n}
open PathCalc (Arc path primitive post)
open WavePhase (Phase Chord linear)
open Virial (divergence)
open Physical (standard)
variable {F : Phase A} {b : Chord n} {u : E n × E n} {k : ℕ} {θ : ℝ}
variable {a : Param n} {f g : E n → ℝ} {X : E n → E n}

lemma error_diag (hg : F.Good (x,x)) (p : E n) : error F ((x,x),p) = 0 := by
  unfold error root
  dsimp only
  rw [← sq,Real.sq_sqrt (hg p).2.2.le,sub_self]

lemma vanish (hg : F.Good (x,x)) (v p : E n) (k : ℕ) :
    result F k (((x,x),v),p) = 0 := by
  induction k generalizing p with
  | zero => exact error_diag hg p
  | succ k ih =>
    have he : (fun p => result F k (((x,x),v),p)) = 0 := funext ih
    simp only [result]
    rw [he,zero_smul]
    simp [divergence]

lemma away (F : Phase A) (a : Param n) (hp : 3 < ‖p‖) (k : ℕ) :
    result F k (a,p) = 0 := by
  induction k generalizing p with
  | zero =>
    simp only [result]
    rw [error,root,root]
    simp only [F.det_outer (b := ((a.1.1,a.1.1),p)) hp,
      F.det_outer (b := ((a.1.2,a.1.2),p)) hp,F.det_outer (b := (a.1,p)) hp,
      Real.sqrt_one,one_mul,sub_self]
  | succ k ih =>
    have he : ((fun p => result F k (a,p)) • speed F a) =ᶠ[𝓝 p] 0 := by
      filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hp)] with q hq
      simp [ih hq]
    simp only [result]
    rw [divergence,he.fderiv_eq]
    simp

lemma support (F : Phase A) (a : Param n) (k : ℕ) :
    tsupport (fun p => result F k (a,p)) ⊆ closedBall 0 3 := by
  refine closure_minimal ?_ isClosed_closedBall
  intro p hp
  rw [mem_closedBall,dist_zero_right]
  exact le_of_not_gt fun h => hp (away F a h k)

lemma compact (F : Phase A) (a : Param n) (k : ℕ) :
    HasCompactSupport (fun p => result F k (a,p)) :=
  (isCompact_closedBall ..).of_isClosed_subset (isClosed_tsupport _) (support F a k)

lemma slice (hg : Good F a.1) (k : ℕ) :
    ContDiff ℝ ∞ (fun p => result F k (a,p)) :=
  contDiff_iff_contDiffAt.mpr fun p =>
    (reg hg a.2 p k).comp (f := fun q => (a,q)) p (contDiffAt_const.prodMk contDiffAt_id)

lemma slice_speed (hg : Good F a.1) : ContDiff ℝ ∞ (speed F a) :=
  contDiff_iff_contDiffAt.mpr fun p =>
    (speed_reg hg a.2 p).comp (f := fun q => (a,q)) p (contDiffAt_const.prodMk contDiffAt_id)

end Corner.WaveDecay
