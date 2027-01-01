module
public import Resonant.RayPath.Hamiltonian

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

abbrev Orbit (n : ℕ) := Arc (State n)
abbrev Args (n : ℕ) := State n × Orbit n

namespace Symbol
variable (A : Symbol n)

def vector (z : State n) : State n := (A.speed z,A.force z)
lemma vector_reg : ContDiff ℝ ∞ A.vector := A.speed_reg.prodMk A.force_reg

def track (b : Args n) : Orbit n := const ℝ unitInterval b.1 + b.2

def drift (b : Args n) : Orbit n :=
  primitive (State n) (post A.vector_reg (track b))

def den (b : Args n) := ⟪(A.drift b 1).1,b.1.2⟫
def duration (b : Args n) := ⟪b.1.1,b.1.2⟫ / A.den b
def foot (b : Args n) := b.1.1 - A.duration b • (A.drift b 1).1
def level (b : Args n) := A.H (A.foot b,b.1.2)
def stretch (b : Args n) := Real.sqrt (‖b.1.2‖^2/A.level b)
def start (b : Args n) : State n := (A.foot b,A.stretch b • b.1.2)

def update (b : Args n) : Orbit n :=
  const ℝ unitInterval (A.start b - b.1) + A.duration b • A.drift b

lemma track_reg : ContDiff ℝ ∞ (track (n := n)) :=
  ((const ℝ (M := State n) unitInterval).contDiff.comp contDiff_fst).add contDiff_snd

lemma drift_reg : ContDiff ℝ ∞ A.drift :=
  (primitive (State n)).contDiff.comp ((PathCalc.smooth A.vector_reg).comp track_reg)

lemma final_reg : ContDiff ℝ ∞ (fun b => A.drift b 1) :=
  (evalCLM ℝ (M := State n) (1:unitInterval)).contDiff.comp A.drift_reg

lemma den_reg : ContDiff ℝ ∞ A.den := A.final_reg.fst.inner ℝ contDiff_fst.snd

variable {A} {b : Args n}

lemma duration_reg (h : A.den b ≠ 0) : ContDiffAt ℝ ∞ A.duration b :=
  (contDiffAt_fst.fst.inner ℝ contDiffAt_fst.snd).div A.den_reg.contDiffAt h

lemma foot_reg (h : A.den b ≠ 0) : ContDiffAt ℝ ∞ A.foot b :=
  contDiffAt_fst.fst.sub ((duration_reg h).smul A.final_reg.contDiffAt.fst)

lemma level_reg (h : A.den b ≠ 0) : ContDiffAt ℝ ∞ A.level b :=
  A.reg.contDiffAt.comp b ((foot_reg h).prodMk contDiffAt_fst.snd)

lemma stretch_reg (h : A.den b ≠ 0) (hl : 0 < A.level b) (hp : b.1.2 ≠ 0) :
    ContDiffAt ℝ ∞ A.stretch b :=
  ((contDiffAt_fst.snd.norm_sq ℝ).div (level_reg h) hl.ne').sqrt
    (div_pos (sq_pos_of_pos (norm_pos_iff.mpr hp)) hl).ne'

lemma update_reg (h : A.den b ≠ 0) (hl : 0 < A.level b) (hp : b.1.2 ≠ 0) :
    ContDiffAt ℝ ∞ A.update b := by
  have hs : ContDiffAt ℝ ∞ A.start b :=
    (foot_reg h).prodMk ((stretch_reg h hl hp).smul contDiffAt_fst.snd)
  exact ((const ℝ (M := State n) unitInterval).contDiff.contDiffAt.comp b (hs.sub contDiffAt_fst)).add
    ((duration_reg h).smul A.drift_reg.contDiffAt)

end Symbol

end Corner.RayPath
