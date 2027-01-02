module
public import Resonant.WavePhase.Bijection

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

abbrev Param (n : ℕ) := (E n × E n) × E n
abbrev Pack (n : ℕ) := Param n × E n

def Good (F : Phase A) (u : E n × E n) :=
  F.Good u ∧ F.Good (u.1,u.1) ∧ F.Good (u.2,u.2)

def root (F : Phase A) (z : State n) := Real.sqrt (F.det ((z.1,z.1),z.2))
def error (F : Phase A) (b : Chord n) :=
  root F (b.1.1,b.2) * root F (b.1.2,b.2) - F.det b

def speed (F : Phase A) (a : Param n) (p : E n) :=
  (F.jacobian (a.1,p)).inverse a.2

def result (F : Phase A) : ℕ → Pack n → ℝ
  | 0 => fun b => error F (b.1.1,b.2)
  | k+1 => fun b => divergence ((fun p => result F k (b.1,p)) • speed F b.1) b.2

lemma root_reg (hg : F.Good (x,x)) (p : E n) : ContDiffAt ℝ ∞ (root F) (x,p) :=
  (F.det_reg.contDiffAt.comp (f := fun z : State n => ((z.1,z.1),z.2)) _
    ((contDiffAt_fst.prodMk contDiffAt_fst).prodMk contDiffAt_snd)).sqrt (hg p).2.2.ne'

lemma error_reg (hg : Good F u) (p : E n) : ContDiffAt ℝ ∞ (error F) (u,p) :=
  (((root_reg hg.2.1 p).comp (f := fun b : Chord n => (b.1.1,b.2)) (u,p)
    (contDiffAt_fst.fst.prodMk contDiffAt_snd)).mul
    ((root_reg hg.2.2 p).comp (f := fun b : Chord n => (b.1.2,b.2)) (u,p)
      (contDiffAt_fst.snd.prodMk contDiffAt_snd))).sub F.det_reg.contDiffAt

lemma speed_reg (hg : Good F u) (v p : E n) :
    ContDiffAt ℝ ∞ (Function.uncurry (speed F)) ((u,v),p) := by
  have hj : ContDiffAt ℝ ∞ (fun b : Pack n => F.jacobian (b.1.1,b.2)) ((u,v),p) :=
    F.jac_reg.contDiffAt.comp _ (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  exact ((hg.1 p).2.1.contDiffAt_map_inverse.comp (f := fun b : Pack n => F.jacobian (b.1.1,b.2)) ((u,v),p) hj).clm_apply contDiffAt_fst.snd

lemma div_reg {X : Pack n → E n} {a : Pack n} (hx : ContDiffAt ℝ ∞ X a) :
    ContDiffAt ℝ ∞ (fun b : Pack n => divergence (fun p => X (b.1,p)) b.2) a := by
  have he : ContDiffAt ℝ ∞ (Function.uncurry (fun b : Pack n => fun p => X (b.1,p))) (a,a.2) :=
    hx.comp (f := fun z : Pack n × E n => (z.1.1,z.2)) _
      (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  have hd := he.fderiv (g := Prod.snd) contDiffAt_snd (m := ∞) (by simp)
  apply ContDiffAt.sum
  intro i _
  exact (EuclideanSpace.proj i : E n →L[ℝ] ℝ).contDiff.contDiffAt.comp _
    (hd.clm_apply (contDiffAt_const (c := standard i)))

lemma reg (hg : Good F u) (v p : E n) (k : ℕ) :
    ContDiffAt ℝ ∞ (result F k) ((u,v),p) := by
  induction k with
  | zero =>
    exact (error_reg hg p).comp (f := fun b : Pack n => (b.1.1,b.2)) _
      (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  | succ k ih =>
    exact div_reg (ih.smul (speed_reg hg v p))

end Corner.WaveDecay
