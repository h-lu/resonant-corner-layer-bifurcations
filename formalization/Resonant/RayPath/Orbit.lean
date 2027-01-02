module
public import Resonant.RayPath.Origin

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

def argument (z : State n) : Args n := (z,PathCalc.small A.update z)
def trajectory (z : State n) : Orbit n := track (A.argument z)
def length (z : State n) := A.duration (A.argument z)
def initial (z : State n) := A.start (A.argument z)
def sweep (z : State n) := A.drift (A.argument z)
def phase (z : State n) := A.length z * (2*‖z.2‖^2)

structure Valid (z : State n) : Prop where
  reg : ContDiffAt ℝ ∞ A.argument z
  nz : A.den (A.argument z) ≠ 0
  level : 0 < A.level (A.argument z)
  dir : z.2 ≠ 0
  solves : A.update (A.argument z) = (A.argument z).2

lemma center (hp : p ≠ 0) :
    A.argument (0,p) = ((0,p),0) ∧ ∀ᶠ z in 𝓝 (0,p), A.Valid z := by
  have hd := (A.den_center hp).ne'
  have ht : ∀ᶠ b in 𝓝 ((0,p),0), A.den b ≠ 0 ∧ 0 < A.level b ∧ b.1.2 ≠ 0 := by
    have he : 0 < A.level ((0,p),0) := by rw [level_zero]; exact sq_pos_of_pos (norm_pos_iff.mpr hp)
    exact (A.den_reg.continuous.continuousAt.eventually_ne hd).and
      (((level_reg hd).continuousAt.eventually (lt_mem_nhds he)).and
        (continuousAt_fst.snd.eventually_ne hp))
  obtain ⟨ha,hb⟩ := PathCalc.branch (ht.mono fun b h => update_reg h.1 h.2.1 h.2.2)
    (Eventually.of_forall (A.update_zero hp))
  have he : A.argument (0,p) = ((0,p),0) := Prod.ext rfl ha
  have hs : ContinuousAt A.argument (0,p) := continuousAt_id.prodMk hb.self_of_nhds.1.continuousAt
  have hu : Tendsto A.argument (𝓝 (0,p)) (𝓝 ((0,p),0)) := he ▸ hs.tendsto
  refine ⟨he,?_⟩
  filter_upwards [hb,hu.eventually ht] with z hz hh
  exact ⟨contDiffAt_id.prodMk hz.1,hh.1,hh.2.1,hh.2.2,hz.2⟩

lemma initial_center (hp : p ≠ 0) : A.trajectory (0,p) 1 = (0,p) := by
  rw [trajectory,(A.center hp).1]
  change (0,p) + (0:State n) = _
  rw [add_zero]

lemma phase_center (p : E n) : A.phase (0,p) = 0 := by
  simp [phase,length,argument]

end Symbol

end Corner.RayPath
