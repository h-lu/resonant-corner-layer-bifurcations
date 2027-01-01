module
public import Resonant.Reading.Slice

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


structure Survey (M : Setup N) where
  data : Data N
  member : data ∈ M.P.S
  labelSet : Set (E N)
  label : Label data labelSet
  y : E N
  surface : y ∈ data.surface
  h : ℝ
  pos : 0 < h
  small : h ≤ 1
  s : ℝ
  r : ℝ
  loc : r = h*s
  within : |r| ≤ data.r₀

namespace Survey
abbrev LineTest (M : Setup N) := Trial M.P (data (M := M))

variable (p₁ : LineTest M)
abbrev curve := p₁.path member
def select : SectionPoint M where
  q := ⟨p₁.spot member (u := Survey.y) (fun p => p.surface.1),p₁.index.surface,p₁.index.labelSet,
    p₁.index.label,p₁.index.r,p₁.index.within⟩
  h := p₁.index.h
  pos := p₁.index.pos
  small := p₁.index.small
  s := p₁.index.s
  loc := p₁.index.loc

def posAt (t : ℝ) (ht : |t| ≤ 1) (y : E N) (hy : y ∈ p₁.index.data.surface) :
    Probe M where
  spot := ⟨curve p₁,p₁.index.member,p₁.valid,t,ht,p₁.index.data.atR y p₁.index.r,
    (at_band (curve p₁).base.valid (curve p₁).base.tube hy p₁.index.within).1⟩
  D := p₁.index.labelSet
  label := p₁.index.label
  h := p₁.index.h
  pos := p₁.index.pos
  small := p₁.index.small

def pulled (G : Survey M → Data N → Field N) (t : ℝ) : Field N :=
  p₁.field G t ∘ (curve p₁).base.tube.π

lemma pull_reg {G : Survey M → Data N → Field N}
    (hs : PathSmooth p₁.index.data.surface (p₁.field G)) :
    PathSmooth p₁.index.data.surface (pulled p₁ G) := by
  intro t ht y hy
  let a := (curve p₁).base
  have he : a.tube.π y = y := (a.tube.base a.valid hy).2
  have hr := hs t ht _ (show a.tube.π y ∈ p₁.index.data.surface by rwa [he])
  exact hr.comp (f := fun z : ℝ × E N => (z.1,a.tube.π z.2)) (t,y)
    (contDiffAt_fst.prodMk ((a.tube.local_info _
      (a.tube.near a.valid hy).self_of_nhds).2.2.1.comp (f := Prod.snd)
      (t,y) contDiffAt_snd))

lemma pull_on (G : Survey M → Data N → Field N) (t : ℝ) :
    EqOn (p₁.field G t) (pulled p₁ G t) p₁.index.data.surface := by
  intro y hy
  rw [pulled,Function.comp_apply,((curve p₁).base.tube.base (curve p₁).base.valid hy).2]

lemma pull_speed (G : Survey M → Data N → Field N) :
    EqOn (speed (p₁.field G)) (speed (pulled p₁ G)) p₁.index.data.surface := by
  intro y hy
  exact congrArg (fun f : Line => deriv f 0) (funext fun t => pull_on p₁ G t hy)

end Survey


end Corner.Reading
