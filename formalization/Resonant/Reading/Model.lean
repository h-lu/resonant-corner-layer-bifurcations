module
public import Resonant.Verge.Sides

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


/-- The last two slots vary the fast coordinate and the logarithm of h. -/
abbrev Input (N : ℕ) := ((ℝ × E N) × ℝ) × ℝ

structure SectionPoint (M : Setup N) where
  q : Marked M.P
  h : ℝ
  pos : 0 < h
  small : h ≤ 1
  s : ℝ
  loc : q.r = h*s

namespace SectionPoint
variable (p₀ : SectionPoint M)
abbrev c := p₀.q.mark.c
abbrev D := p₀.q.D
abbrev d := p₀.c.base.d
def probe : Probe M := ⟨p₀.q.hit,p₀.D,p₀.q.label,p₀.h,p₀.pos,p₀.small⟩
def origin : Input N := ((p₀.q.mark.point,0),0)
def step (z : Input N) := p₀.h * Real.exp z.2
def param (fast : Bool) (z : Input N) :=
  if fast then p₀.s+z.1.2 else p₀.q.r / p₀.step z
def depthAt (fast : Bool) (z : Input N) :=
  if fast then p₀.step z * p₀.param true z else p₀.q.r
def footAt (z : Input N) := p₀.c.base.tube.π z.1.1.2
def rayAt (fast : Bool) (z : Input N) : Ray N :=
  ((z.1.1.1,p₀.footAt z),p₀.depthAt fast z)
def target (fast : Bool) (z : Input N) := point p₀.c (p₀.rayAt fast z)

lemma positive (z : Input N) : 0 < p₀.step z := mul_pos p₀.pos (Real.exp_pos _)

@[simp] lemma step_origin : p₀.step p₀.origin = p₀.h := by simp [step,origin]
@[simp] lemma param_origin (fast : Bool) : p₀.param fast p₀.origin = p₀.s := by
  cases fast <;> simp [param,p₀.loc,mul_div_cancel_left₀ _ p₀.pos.ne',origin,step]
@[simp] lemma depth_origin (fast : Bool) : p₀.depthAt fast p₀.origin = p₀.q.r := by
  cases fast <;> simp [depthAt,p₀.loc]
@[simp] lemma foot_origin : p₀.footAt p₀.origin = p₀.q.mark.x :=
  (p₀.c.base.tube.base p₀.c.base.valid p₀.q.surface).2
@[simp] lemma ray_origin (fast : Bool) : p₀.rayAt fast p₀.origin = p₀.q.start := by
  rw [rayAt,foot_origin,depth_origin]; rfl
@[simp] lemma target_origin (fast : Bool) :
    p₀.target fast p₀.origin = p₀.probe.spot.point := by
  rw [target,ray_origin]; rfl

lemma bounded (M : Setup N) : ∃ C > 0, ∀ p : SectionPoint M, ‖p.origin‖ ≤ C := by
  obtain ⟨C,hC,hb⟩ := point_bound M.P
  exact ⟨C,hC,fun p => by simpa [origin,Prod.norm_def] using hb p.q.mark⟩

lemma radius (M : Setup N) : ∃ C > 0, ∀ p : SectionPoint M, ‖p.q.r‖ ≤ C := by
  obtain ⟨C,hC,hb⟩ := radius_bound M.P.compact
  exact ⟨C,hC,fun p => by rw [Real.norm_eq_abs]; exact p.q.within.trans (hb _ p.q.mark.member)⟩

end SectionPoint

end Corner.Reading
