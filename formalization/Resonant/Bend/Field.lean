module
public import Resonant.Bend.Bound

@[expose] public noncomputable section
namespace Corner.Bend
open Set Filter Topology Metric MeasureTheory TopologicalSpace TauCeti
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Outside RefBuild Mobile Shore Sample NormalODE
variable {ι κ X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {x : X} {f : X → Y} {g : Y → Z} {a : ι → X} {F : ι → X → Y}
  {G : ι → Y → Z} {H : ι → X → Z} {w : ι → ℝ} {i j k n : ℕ} {C : ℝ}
open Gauge Lens OuterPath Weave FirstTrace Plumb Physical
variable {q : ι → ℝ} {U : ι → X → ℝ} {B : ι → X → ℝ} {V : ι → Y → ℝ}
variable {N : ℕ} {M : Setup N} {b : ι → Probe M} {L A : ℝ}
    {p : Probe M} {u : Piece N} {v : Normal} {P : Product M v}
    {y : E N} {s r t h : ℝ} {R : Set (E N)}
variable {z n₀ : E N} {D₀ : Set (E N)}
variable {m : ℤ} {l : ℕ} {fast : Bool}
open Reading Reading.SectionPoint
open Reading.Survey
variable {σ : ℝ} {d : Data N} {c : Sample.Path N}


def traceTest (P : Product M v) (i : ℕ) (p : Survey M) (d : Data N) (y : E N) :=
  logD i (fun h => traceError d (P.U d p.labelSet h) p.r y -
    innerTerm v d p.labelSet M.χ h y p.r) p.h

def actual (P : Product M v) (p : LineTest M) (z : Input N) :=
  let d := vary p.index.data p.g z.1.1.1
  let h := p.index.h * Real.exp z.2
  traceError d (P.U d p.index.labelSet h) p.index.r z.1.1.2 -
    innerTerm v d p.index.labelSet M.χ h z.1.1.2 p.index.r

lemma trace_extract (P : Product M v) (i : ℕ) (p : LineTest M) :
    Function.uncurry (p.field (traceTest P i)) = extract i 0 (actual P p) := by
  funext z
  simp only [Reading.extract,zeroJet,lastJet,iteratedDeriv_zero]
  rfl

lemma trace_pull (P : Product M v) (i : ℕ) (p : LineTest M) :
    Function.uncurry (pulled p (traceTest P i)) = extract i 0 (raw P (select p)) := by
  funext z
  change Function.uncurry (p.field (traceTest P i))
    (z.1,(curve p).base.tube.π z.2) = _
  rw [trace_extract]
  have hu (t : ℝ) : P.U (vary p.index.data p.g t) p.index.labelSet =
      P.f ((curve p).run t) p.index.labelSet :=
    family_run P.f (curve p) p.index.labelSet _
  simp only [Reading.extract,zeroJet,lastJet,actual,hu]
  rfl

lemma actual_reg (P : Product M v) (hv : Calibrated v) (p : LineTest M) (ht : |t| ≤ 1)
    (hy : y ∈ p.index.data.surface) :
    ContDiffAt ℝ ∞ (actual P p) (((t,y),0),0) := by
  let z : Input N := (((t,y),0),0)
  let a := (curve p).base
  let H (w : Input N) := p.index.h * Real.exp w.2
  let X (w : Input N) := a.d.atR w.1.1.2 p.index.r
  have hH : ContDiffAt ℝ ∞ H z := contDiffAt_const.mul contDiffAt_snd.exp
  have eh : H z = p.index.h := by simp [H,z]
  have hX : ContDiffAt ℝ ∞ X z := (atR_smooth a.valid hy p.index.r).comp
    (f := fun w : Input N => (w.1.1.2,p.index.r)) z
    (contDiffAt_fst.fst.snd.prodMk contDiffAt_const)
  have hu := at_read P p ht hy
  rw [← eh] at hu
  have hf := hu.comp (f := fun w : Input N => (H w,w.1.1.1,X w)) z
    (hH.prodMk (contDiffAt_fst.fst.fst.prodMk hX))
  have hc : X z ∈ a.d.closed := (at_band a.valid a.tube hy p.index.within).1
  have hm := (a.valid.mean_smooth _ hc).comp (f := X) z hX
  have hg := ((curve p).smooth _ hc).comp (f := X) z hX
  have hp := hm.add (contDiffAt_fst.fst.fst.smul hg)
  have ha := (traceAbs_reg a.valid hy (r := p.index.r) p.index.within).comp
    (f := fun w : Input N => w.1.1.2) z contDiffAt_fst.fst.snd
  have hi := innerTerm_reg a.valid hv (D := p.index.labelSet) p.index.label hy
    (h := H z) (by rw [eh]; exact p.index.pos) p.index.r M.χ
  exact ((hf.sub hp).sub ha).sub (hi.comp (f := fun w => (H w,w.1.1.2,p.index.r)) z
    (hH.prodMk (contDiffAt_fst.fst.snd.prodMk contDiffAt_const)))

lemma trace_joint (P : Product M v) (hv : Calibrated v) (i : ℕ) (p : LineTest M) :
    PathSmooth p.index.data.surface (p.field (traceTest P i)) := by
  intro t ht y hy
  rw [trace_extract]
  exact extract_smooth (actual_reg P hv p ht hy) i 0

lemma trace_bound (P : Product M v) (hv : Calibrated v) (i j : ℕ) :
    ∃ C > 0, ∀ p : Survey M, AlongField p.data (M.P.Y p.data) p.data.surface
      (traceTest P i p) (fun f => covNorm p.data f j p.y) (C*sizeAt p.h p.s) :=
  via_sheet (W := fun p : Survey M => sizeAt p.h p.s) (raw_bound P hv) i 0
    (fun _ => rfl) (trace_pull P i) (trace_joint P hv i) j


end Corner.Bend
