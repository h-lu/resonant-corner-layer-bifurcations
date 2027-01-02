module
public import Resonant.Reading.Expansion
public import Resonant.Reference.PhysicalSmooth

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


lemma times_coeff {B : ι → X → Line} (h : Growth a m B) (hf : Tame a U) :
    Growth a m (fun i => NormalODE.coeff (U i) * B i) := by
  refine Growth.of_weight (fun i s => ((hf.smooth i).comp
    (f := Prod.fst) (a i,s) contDiffAt_fst).mul (h.smooth i s)) ?_
  intro k
  have hu := ((Weighted.unit (hf.reindex (Prod.fst (β := ℝ)))).mul
    ((h.reindex Prod.fst).weight k Prod.snd)).change
      (v := fun i : ι × ℝ => br (m-k) i.2) (fun _ => one_mul _)
  exact hu.congr fun i => .of_forall fun y => iteratedDeriv_const_mul_field _ _

def fullFace (M : Setup N) (v : Normal) (σ : ℝ) : SymbolFamily M :=
  fun p => Sample.along (face v σ p.D) p.mark.c ∘ point p.mark.c

lemma full_reg (hv : Calibrated v) (hσ : Side σ) (p : Marked M.P) :
    Reg (zone p.mark.c) (fullFace M v σ p) :=
  pull_reg (face_joint (c := p.mark.c) M.P hv hσ p.label) point_smooth (point_maps p.mark.c)

lemma full_growth (M : Setup N) (hv : Calibrated v) (hσ : Side σ) (m : ℤ) :
    Growth Marked.start m (fullFace M v σ) :=
  Growth.comp (F := fun p : Marked M.P => point p.mark.c) (a := Marked.start)
    (face_growth hv hσ (b := Marked.hit) (D := Marked.D) Marked.label Marked.hit_mem m)
    (map_bound M.P)

def difference (M : Setup N) (v : Normal) (σ : ℝ) : SymbolFamily M :=
  fun p => fullFace M v σ p +
    NormalODE.coeff (fun z => -M.χ z.2) * RefBuild.center (fullFace M v σ p)

lemma diff_reg (hv : Calibrated v) (hσ : Side σ) (p : Marked M.P) :
    Reg (zone p.mark.c) (difference M v σ p) := by
  have hf := full_reg (M := M) hv hσ p
  refine hf.add (Reg.mul (F := NormalODE.coeff (fun z : Ray N => -M.χ z.2))
    (fun z _ s => ?_) (pull_reg (A := fun z : Ray N => (z.1,0)) hf
      (fun _ _ => contDiffAt_fst.prodMk contDiffAt_const)
        fun _ hz => (zone_star p.mark.c).base hz))
  exact (M.cut.cut.2.1.contDiffAt.comp (f := fun z : Ray N × ℝ => z.1.2)
    (z,s) contDiffAt_fst.snd).neg

lemma diff_growth (M : Setup N) (hv : Calibrated v) (hσ : Side σ) (m : ℤ) :
    Growth Marked.start m (difference M v σ) := by
  have hf := full_growth M hv hσ m
  have hm : Tame (Marked.start (P := M.P)) (fun _ z => (z.1,(0:ℝ))) :=
    Tame.fixed (contDiff_fst.prodMk contDiff_const) (Marked.bounded M.P)
  have hc := Growth.comp (a := Marked.start) (F := fun _ z => (z.1,(0:ℝ)))
    (hf.reindex Gauge.origin) hm
  have ht : Tame (Marked.start (P := M.P)) (fun _ z => -M.χ z.2) :=
    Tame.fixed (M.cut.cut.2.1.comp contDiff_snd).neg (Marked.bounded M.P)
  exact hf.plus (times_coeff hc ht)


end Corner.Bend
