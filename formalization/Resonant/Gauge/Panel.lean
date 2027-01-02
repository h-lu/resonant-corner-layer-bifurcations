module
public import Resonant.Gauge.Recenter

@[expose] public noncomputable section
namespace Corner.Gauge
open Set Filter Topology Metric MeasureTheory TopologicalSpace TauCeti
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Outside RefBuild Mobile Shore Sample NormalODE
variable {ι κ X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {x : X} {f : X → Y} {g : Y → Z} {a : ι → X} {F : ι → X → Y}
  {G : ι → Y → Z} {H : ι → X → Z} {w : ι → ℝ} {i j k n : ℕ} {C D : ℝ}
variable {m l : ℤ} {W H : ι → X → Line} {V : X → Line} {O K : Set X} {s t : ℝ}
open Whorl
variable {N : ℕ} {P : Pool N} {v : Normal} {R : Whorl.Branches P v}
  {b : ι → Spot P} {D : ι → Set (E N)} {c : Sample.Path N}
  {x y : E N} {S : Set (E N)} {r : ℝ}


def stage (R : Whorl.Branches P v) (j : ℕ) (p : Marked P) :=
  shift R p.mark.c p.D j
def tail (R : Whorl.Branches P v) (j : ℕ) (p : Marked P) :=
  rest R p.mark.c p.D j

lemma next_growth (h : Growth Marked.start ((j:ℤ)+1) (stage R j)) :
    Growth Marked.start ((j:ℤ)+2) (tail R j) := by
  have hh := h.reindex (fun z : Marked P × unitI => z.1.shrink z.2)
  have hp : Growth Marked.start ((j:ℤ)+1) (fun p => peel (stage R j p)) :=
    peel_growth (p := Marked.start) (B := stage R j) (U := fun p : Marked P => zone p.mark.c) 
      (fun p => zone_open p.mark.c) (fun p => zone_star p.mark.c)
      (fun p => shift_reg (c := p.mark.c) (S := p.D) R p.label j) Marked.mem (Marked.bounded P) hh
  refine (((time_growth P).multiply hp).mono (by omega)).congr fun p => ?_
  exact (rest_eq (shift_reg (c := p.mark.c) (S := p.D) R p.label j)).eventuallyEq_of_mem ((zone_open _).mem_nhds p.mem)

lemma shift_growth (R : Whorl.Branches P v) (j : ℕ) :
    Growth Marked.start ((j:ℤ)+1) (stage R j) := by
  induction j with
  | zero => simpa only [Nat.cast_zero,zero_add] using! chartLayer_growth R 0
  | succ j ih =>
    exact ((chartLayer_growth R (j+1)).mono ((index_bound _).trans (by omega))).plus
      ((next_growth ih).mono (by omega))

lemma rest_growth (R : Whorl.Branches P v) (j : ℕ) :
    Growth Marked.start ((j:ℤ)+2) (tail R j) :=
  next_growth (shift_growth R j)

def origin (p : Marked P) : Marked P :=
  {p with r := 0, within := by rw [abs_zero]; exact p.mark.c.base.valid.tube.1.le}

lemma coeff_growth (R : Whorl.Branches P v) (j : ℕ) :
    Growth (fun p : Marked P => p.mark.point) ((j:ℤ)+1)
      (fun p => along (coeff R p.D j) p.mark.c) := by
  have ht : Tame (fun p : Marked P => p.mark.point)
      (fun _ z => (z,(0:ℝ))) :=
    ((spots P).reindex Marked.mark).pair (Tame.const 0 _)
  exact Growth.comp (a := fun p : Marked P => p.mark.point) (F := fun _ z => (z,(0:ℝ)))
    ((shift_growth R j).reindex origin) ht


end Corner.Gauge
