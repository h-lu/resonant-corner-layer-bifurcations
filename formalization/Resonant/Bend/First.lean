module
public import Resonant.Bend.Faces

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


def first (P : Product M v) (σ : ℝ) : SymbolFamily M :=
  fun p => layerSheet P 1 p + time _ * peel (difference M v σ p)

lemma first_reg (P : Product M v) (hv : Calibrated v) (hσ : Side σ) (p : Marked M.P) :
    Reg (zone p.mark.c) (first P σ p) :=
  (chartLayer_reg (c := p.mark.c) P.R p.label 1).add
    (Reg.mul (F := time _) (fun _ _ _ => contDiffAt_snd)
      (peel_reg (diff_reg (M := M) hv hσ p) (zone_open _) (zone_star _)))

lemma first_growth (P : Product M v) (hv : Calibrated v) (hσ : Side σ) :
    Growth Marked.start (-1) (first P σ) := by
  have hf := (diff_growth M hv hσ (-2)).reindex (fun z : Marked M.P × unitI => z.1.shrink z.2)
  have hp : Growth Marked.start (-2) (fun p => peel (difference M v σ p)) :=
    peel_growth (p := Marked.start) (B := difference M v σ)
      (U := fun p => zone p.mark.c) (fun _ => zone_open _) (fun _ => zone_star _)
      (diff_reg hv hσ) Marked.mem (Marked.bounded M.P) hf
  exact (chartLayer_growth P.R 1).plus (((time_growth M.P).multiply hp).mono (by decide))

lemma face_value (P : Product M v) (hv : Calibrated v) (p : Marked M.P)
    {z : Ray N} (hz : z ∈ zone p.mark.c) (hs : 0 ≤ σ*s) :
    let a := p.mark.c.run z.1.1
    fullFace M v σ p z s = via a.tube
      (deficit (P.R.layer a p.D 0) (ratio a.tube) σ) (z.1.2,z.2) s := by
  let a := p.mark.c.run z.1.1
  let x := a.tube.X (z.1.2,z.2)
  have hx : x ∈ region a.tube := chart_map a.valid a.tube (x := (z.1.2,z.2)) hz
  have hpos : 0 < scale a x := (scale_pos a.valid a.tube).2 _ hx
  have hu : -1 ≤ σ*(scale a x*s) := by
    rw [mul_left_comm]
    exact (show (-1:ℝ) ≤ 0 by norm_num).trans (mul_nonneg hpos.le hs)
  exact face_eq hv P.R (a := a) p.label hx hu

lemma difference_value (P : Product M v) (hv : Calibrated v) (p : Marked M.P)
    {z : Ray N} (hz : z ∈ zone p.mark.c) (hs : 0 ≤ σ*s) :
    let a := p.mark.c.run z.1.1
    difference M v σ p z s =
      gapProfile a.tube (P.R.layer a p.D) M.χ σ (z.1.2,z.2) s := by
  have hc := (zone_star p.mark.c).base hz
  simp only [difference,Pi.add_apply,Pi.mul_apply,NormalODE.coeff,RefBuild.center,
    face_value P hv p hz hs,face_value P hv p hc hs,gapProfile,Pi.neg_apply,neg_mul,sub_eq_add_neg]

lemma difference_zero (M : Setup N) (v : Normal) (σ : ℝ) (p : Marked M.P)
    (z : ℝ × E N) (s : ℝ) : difference M v σ p (z,0) s = 0 := by
  have hc : M.χ 0 = 1 := M.cut.cut.2.2.1.self_of_nhds
  simp [difference,NormalODE.coeff,RefBuild.center,hc]


end Corner.Bend
