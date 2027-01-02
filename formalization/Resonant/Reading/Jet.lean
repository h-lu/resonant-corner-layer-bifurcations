module
public import Resonant.Reading.Transfer

@[expose] public noncomputable section
namespace Corner.Reading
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
open SectionPoint
open Survey


def jetTest (P : Product M v) (l i k : ℕ) (p : Survey M) (d : Data N) (y : E N) :=
  iteratedDeriv k (fun s => logD i (fun h =>
    jetError d (P.U d p.labelSet) (P.W d p.labelSet) l h y s) p.h) p.s

def rawJet (P : Product M v) (l : ℕ) (p : LineTest M) (z : Input N) :=
  let d := vary p.index.data p.g z.1.1.1
  jetError d (P.U d p.index.labelSet) (P.W d p.index.labelSet) l
    (p.index.h * Real.exp z.2) z.1.1.2 (p.index.s + z.1.2)

lemma shifted_iter (f : Line) (s : ℝ) (k : ℕ) :
    iteratedDeriv k f s = iteratedDeriv k (fun u => f (s+u)) 0 := by
  simp only [iteratedDeriv_comp_const_add,add_zero]

lemma jet_extract (P : Product M v) (l i k : ℕ) (p : LineTest M) :
    Function.uncurry (p.field (jetTest P l i k)) = extract i k (rawJet P l p) := by
  funext z
  exact shifted_iter (fun s => logD i (fun h =>
    let d := vary p.index.data p.g z.1
    jetError d (P.U d p.index.labelSet) (P.W d p.index.labelSet) l h z.2 s) _) _ _

lemma jet_pull (P : Product M v) (l i k : ℕ) (p : LineTest M) :
    Function.uncurry (pulled p (jetTest P l i k)) = extract i k (expanded P l (select p)) := by
  funext z
  change Function.uncurry (p.field (jetTest P l i k))
    (z.1,(curve p).base.tube.π z.2) = _
  rw [jet_extract]
  have hw (t : ℝ) : P.W (vary p.index.data p.g t) p.index.labelSet =
      P.R.center ((curve p).run t) p.index.labelSet :=
    jets_path P.R (curve p) p.index.labelSet _
  have hu' (t : ℝ) : P.U (vary p.index.data p.g t) p.index.labelSet =
      P.f ((curve p).run t) p.index.labelSet :=
    family_run P.f (curve p) p.index.labelSet _
  simp only [extract,zeroJet,lastJet,rawJet,hu',hw]
  rfl

lemma raw_reg (P : Product M v) (l : ℕ) (p : LineTest M) (ht : |t| ≤ 1)
    (hy : y ∈ p.index.data.surface) :
    ContDiffAt ℝ ∞ (rawJet P l p) (((t,y),0),0) := by
  let z : Input N := (((t,y),0),0)
  let d := p.index.data
  let a := (curve p).base
  let H (w : Input N) := p.index.h * Real.exp w.2
  let S (w : Input N) := p.index.s + w.1.2
  let X (w : Input N) := d.atR w.1.1.2 (H w * S w)
  have hH : ContDiffAt ℝ ∞ H z := contDiffAt_const.mul contDiffAt_snd.exp
  have hS : ContDiffAt ℝ ∞ S z := contDiffAt_const.add contDiffAt_fst.snd
  have eh : H z = p.index.h := by simp [H,z]
  have es : S z = p.index.s := by simp [S,z]
  have er : H z * S z = p.index.r := by rw [eh,es,p.index.loc]
  have hx : X z = d.atR y p.index.r := by dsimp only [X]; rw [er]
  have hX : ContDiffAt ℝ ∞ X z := (atR_smooth a.valid hy _).comp
    (f := fun w => (w.1.1.2,H w*S w)) z (contDiffAt_fst.fst.snd.prodMk (hH.mul hS))
  have hu := at_read P p ht hy
  rw [← hx,← eh] at hu
  have hf := hu.comp (f := fun w : Input N => (H w,w.1.1.1,X w)) z
    (hH.prodMk (contDiffAt_fst.fst.fst.prodMk hX))
  have hc : d.atR y p.index.r ∈ d.closed := (at_band a.valid a.tube hy p.index.within).1
  rw [← hx] at hc
  have hm := (a.valid.mean_smooth _ hc).comp (f := X) z hX
  have hg' := ((curve p).smooth _ hc).comp (f := X) z hX
  have hp := hm.add (contDiffAt_fst.fst.fst.smul hg')
  have hn := (contDiffAt_const (c := (2:ℝ)) |>.mul (hf.sub hp)).div hH
    (by rw [eh]; exact p.index.pos.ne')
  refine hn.sub (contDiffAt_const.mul (ContDiffAt.sum (f := fun j (w : Input N) =>
    H w^j * P.W (vary d p.g w.1.1.1) p.index.labelSet j w.1.1.2 (S w)) ?_))
  intro j _
  exact (hH.pow _).mul ((jets_joint (c := curve p) P.R p.index.label j t hy _).comp
    (f := fun w => (w.1.1,S w)) z (contDiffAt_fst.fst.prodMk hS))

lemma jet_joint (P : Product M v) (l i k : ℕ) (p : LineTest M) :
    PathSmooth p.index.data.surface (p.field (jetTest P l i k)) := by
  intro t ht y hy
  rw [jet_extract]
  exact extract_smooth (raw_reg P l p ht hy) i k


end Corner.Reading
