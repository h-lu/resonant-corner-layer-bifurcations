module
public import Resonant.Gauge.Rays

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


lemma map_bound (P : Pool N) : Tame (Marked.start (P := P)) (fun p => point p.mark.c) := by
  let a := Marked.start (P := P)
  let A (p : Marked P) := p.mark.c.base.tube
  let f (p : Marked P) (z : Ray N) := (A p).π z.1.2
  let g (p : Marked P) := p.mark.c.base.d.normal
  have hf : Tame a f := by
    have hp := (foot_seen (P := P) (b := Marked.mark)
      (fun p => on_surface _ p.surface)).tame
    exact Tame.comp (F := fun _ => Prod.fst) (a := a) hp
      (Tame.fixed contDiff_fst (Marked.bounded P))
  have hg : Tame (fun p => f p (a p)) g := by
    have he (p : Marked P) : f p (a p) = p.mark.x :=
      ((A p).base p.mark.c.base.valid p.surface).2
    simp_rw [he]
    refine ⟨fun p => Zoom.normal_inf p.mark.c.base.valid p.surface,fun k => ?_⟩
    obtain ⟨C,hC,h⟩ := normal_bounds P.compact k
    exact ⟨C,hC,fun p => h _ p.mark.member _ p.surface⟩
  have hn := Tame.comp (F := f) (a := a) hg hf
  have ht : Tame a (fun _ z => z.1.1) :=
    Tame.fixed contDiff_fst.fst (Marked.bounded P)
  have hr : Tame a (fun _ => Prod.snd) :=
    Tame.fixed contDiff_snd (Marked.bounded P)
  have hu := (hr.pair hn).post (g := fun z : ℝ × E N => z.1 • z.2)
    (contDiff_fst.smul contDiff_snd)
  exact ht.pair (hf.plus hu)

lemma time_symbol (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    Both (univ : Set X) 1 (time X) :=
  fun _ hσ => pull_symbol (A := fun _ => (0 : E 1)) (time_bound isOpen_univ hσ)
    isOpen_univ (fun _ _ => contDiffAt_const) (fun _ _ => mem_univ _)

lemma time_growth (P : Pool N) :
    Growth (Marked.start (P := P)) 1 (fun _ => time (Ray N)) := by
  obtain ⟨C,_,h⟩ := Marked.bounded P
  exact Growth.fixed (time_symbol _) (subset_univ _) (isCompact_closedBall 0 C)
    (fun i => by rw [mem_closedBall,dist_zero_right]; exact h i)

def chartLayer (R : Whorl.Branches P v) (c : Sample.Path N) (S : Set (E N)) (j : ℕ) :=
  along (layer R S j) c ∘ point c

lemma chartLayer_reg (R : Whorl.Branches P v) (hS : Label c.base.d S) (j : ℕ) :
    Reg (zone c) (chartLayer R c S j) :=
  pull_reg (layer_joint R hS j) point_smooth (point_maps c)

lemma chartLayer_growth (R : Whorl.Branches P v) (j : ℕ) :
    Growth (Marked.start (P := P)) (idx j) (fun p => chartLayer R p.mark.c p.D j) :=
  Growth.comp (F := fun p : Marked P => point p.mark.c) (a := Marked.start)
    (layer_growth R (b := Marked.hit) (D := Marked.D) Marked.label Marked.hit_mem j)
    (map_bound P)


end Corner.Gauge
