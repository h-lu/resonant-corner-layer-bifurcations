module
public import Resonant.Gauge.Peel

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


abbrev Ray (N : ℕ) := (ℝ × E N) × ℝ

def zone (c : Sample.Path N) : Set (Ray N) :=
  {z | (z.1.2,z.2) ∈ RefBuild.chart c.base.tube}

def point (c : Sample.Path N) (z : Ray N) : ℝ × E N :=
  (z.1.1,c.base.tube.X (z.1.2,z.2))

lemma zone_open (c : Sample.Path N) : IsOpen (zone c) :=
  (RefBuild.chart_open c.base.tube).preimage
    (show Continuous (fun z : Ray N => (z.1.2,z.2)) from continuous_fst.snd.prodMk continuous_snd)

lemma zone_star (c : Sample.Path N) : radialStar (zone c) := by
  rintro ⟨z,w⟩ hw
  exact chart_star c.base.tube (a := ((z.1.2,z.2),w)) ⟨hw.1,hw.2⟩

lemma point_smooth (z : Ray N) (hz : z ∈ zone c) : ContDiffAt ℝ ∞ (point c) z :=
  contDiffAt_fst.fst.prodMk ((RefBuild.chart_smooth c.base.valid _ _ hz).comp
    (f := fun z : Ray N => (z.1.2,z.2)) z (contDiffAt_fst.snd.prodMk contDiffAt_snd))

lemma point_maps (c : Sample.Path N) :
    MapsTo (point c) (zone c) (univ ×ˢ region c.base.tube) :=
  fun z hz => ⟨mem_univ _,RefBuild.chart_map c.base.valid _
    (x := (z.1.2,z.2)) hz⟩

lemma on_surface (a : Site N) (hy : y ∈ a.d.surface) : y ∈ band a.d :=
  ⟨hy.1,(infDist_zero_of_mem hy).trans_le a.valid.tube.1.le⟩

structure Marked (P : Pool N) where
  mark : Spot P
  surface : mark.x ∈ mark.c.base.d.surface
  D : Set (E N)
  label : Label mark.c.base.d D
  r : ℝ
  within : |r| ≤ mark.c.base.d.r₀

namespace Marked
variable (p : Marked P)
def start : Ray N := (p.mark.point,p.r)
def hit : Spot P :=
  {p.mark with x := p.mark.c.base.tube.X (p.mark.x,p.r)
               closed := by
                 rw [Collar.X,(p.mark.c.base.tube.base p.mark.c.base.valid p.surface).2]
                 exact (at_band p.mark.c.base.valid p.mark.c.base.tube p.surface p.within).1}

lemma mem : p.start ∈ zone p.mark.c :=
  panel_chart p.mark.c.base.valid p.mark.c.base.tube (on_panel p.surface p.within)

lemma hit_mem : p.hit.x ∈ band p.hit.c.base.d := by
  change p.mark.c.base.tube.X _ ∈ band p.mark.c.base.d
  rw [Collar.X,(p.mark.c.base.tube.base p.mark.c.base.valid p.surface).2]
  exact at_band p.mark.c.base.valid p.mark.c.base.tube p.surface p.within

def shrink (t : unitI) : Marked P := {p with
  r := t.val*p.r
  within := by
    rw [abs_mul,abs_of_nonneg t.property.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) t.property.2).trans p.within}

lemma bounded (P : Pool N) : ∃ C > 0, ∀ p : Marked P, ‖p.start‖ ≤ C := by
  obtain ⟨C,hC,hc⟩ := point_bound P
  obtain ⟨D,hD,hd⟩ := radius_bound P.compact
  refine ⟨max C D,by positivity,fun p => ?_⟩
  rw [start,Prod.norm_def,Real.norm_eq_abs]
  exact max_le_max (hc p.mark) (p.within.trans (hd _ p.mark.member))

end Marked


end Corner.Gauge
