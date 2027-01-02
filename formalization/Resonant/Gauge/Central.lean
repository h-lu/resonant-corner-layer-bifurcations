module
public import Resonant.Gauge.Paths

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
variable {N : ℕ} {d : Data N} {x y : E N} {f₀ : ℝ → Field N}
  {P : Pool N} {v : Normal} {R : Whorl.Branches P v}
  {d₀ : ι → Data N} {u : ι → E N} {B : ι → Field N}
  {b : ι → Spot P} {c : Sample.Path N} {D : Set (E N)}


def jets (R : Whorl.Branches P v) : Jets N := fun d D =>
  if h : Geometry d then R.center ⟨d,h⟩ D else 0

lemma jets_site (R : Whorl.Branches P v) (a : Site N) (D : Set (E N)) :
    jets R a.d D = R.center a D := by rw [jets,dite_eq_left a.valid]

lemma jets_path (R : Whorl.Branches P v) (c : Sample.Path N) (D : Set (E N)) (t : ℝ) :
    jets R (vary c.base.d c.g t) D = R.center (c.run t) D :=
  jets_site R (c.run t) D

lemma jets_joint (R : Whorl.Branches P v) (hD : Label c.base.d D)
    (j : ℕ) (t : ℝ) (hy : y ∈ c.base.d.surface) (s : ℝ) :
    ContDiffAt ℝ ∞ (fun z : (ℝ × E N) × ℝ =>
      jets R (vary c.base.d c.g z.1.1) D j z.1.2 z.2) ((t,y),s) := by
  simp_rw [jets_path R c]
  exact coeff_reg R hD j (t,y)
    ⟨mem_univ _,(c.base.tube.near c.base.valid hy).self_of_nhds⟩ s

lemma jets_local (R : Whorl.Branches P v) (hv : Calibrated v)
    {d e : Data N} (hd : Geometry d) (he : Geometry e)
    {D F : Set (E N)} (hD : Label d D) (hF : Label e F)
    (hy : y ∈ d.surface ∩ e.surface) (hs : y ∈ D ↔ y ∈ F)
    (hq : JetEq {y} d.q e.q) (hp : JetEq {y} (Lap d.p) (Lap e.p)) (i : ℕ) (s : ℝ) :
    jets R d D i y s = jets R e F i y s := by
  rw [jets,dite_eq_left hd,jets,dite_eq_left he]
  exact R.locality (a := ⟨d,hd⟩) (b := ⟨e,he⟩) (y := y) hv hD hF ⟨hd,he,hy.1,hy.2,hq,hp⟩ hs i s

structure Face (P : Pool N) where
  data : Data N
  member : data ∈ P.S
  D : Set (E N)
  label : Label data D
  y : E N
  surface : y ∈ data.surface
  s : ℝ

namespace Face

def sample (p : Trial P (Face.data (P := P))) : Marked P where
  mark := p.spot Face.member (u := Face.y) (fun i => i.surface.1)
  surface := p.index.surface
  D := p.index.D
  label := p.index.label
  r := 0
  within := by rw [abs_zero]; exact (P.compact.1 _ p.index.member).tube.1.le

def test (R : Whorl.Branches P v) (l k : ℕ) (p : Face P) (d : Data N) (z : E N) :=
  iteratedDeriv k (jets R d p.D l z) p.s

lemma run (R : Whorl.Branches P v) (p : Trial P (Face.data (P := P))) (l k : ℕ) :
    Function.uncurry (p.field (test R l k)) =
      fun z => rd (along (coeff R p.index.D l) (p.path Face.member)) k z p.index.s := by
  funext z
  exact congrArg (fun U : Coeff N => iteratedDeriv k (U l z.2) p.index.s)
    (jets_path R (p.path Face.member) p.index.D z.1)

lemma joint (R : Whorl.Branches P v) (l k : ℕ)
    (p : Trial P (Face.data (P := P))) :
    PulseTrace.Joint p.index.data (p.field (test R l k)) := by
  intro t x hx
  rw [run]
  let c := p.path Face.member
  exact ((coeff_reg (c := c) R p.index.label l).line k).at_s
    (x := (t,x)) ⟨mem_univ _,(c.base.tube.near c.base.valid hx).self_of_nhds⟩ _

lemma test_bound (R : Whorl.Branches P v) (l k : ℕ) :
    TrialBound P Face.data Face.y (fun p => br ((l:ℤ)+1-k) p.s) (test R l k) := by
  have h := ((coeff_growth R l).reindex Face.sample).weight k (fun p => p.index.s)
  exact h.congr fun p => Filter.EventuallyEq.of_eq (run R p l k)

end Face


end Corner.Gauge
