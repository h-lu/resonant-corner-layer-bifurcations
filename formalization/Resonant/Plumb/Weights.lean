module
public import Resonant.Plumb.LogSlope

@[expose] public noncomputable section
namespace Corner.Plumb
open Set Filter Topology Metric MeasureTheory TopologicalSpace TauCeti
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Outside RefBuild Mobile Shore Sample NormalODE
variable {ι κ X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {x : X} {f : X → Y} {g : Y → Z} {a : ι → X} {F : ι → X → Y}
  {G : ι → Y → Z} {H : ι → X → Z} {w : ι → ℝ} {i j k n : ℕ} {C D : ℝ}
open Gauge Lens OuterPath Weave FirstTrace
variable {q : ι → ℝ} {U : ι → X → ℝ} {B : ι → X → ℝ} {V : ι → Y → ℝ}
variable {N : ℕ} {M : Setup N} {b : ι → Probe M} {L A : ℝ}
    {p : Probe M} {u : Piece N} {v : Normal} {P : Product M v}
    {d : Data N} {y : E N} {s r t h : ℝ} {c : Sample.Path N} {R : Set (E N)}
variable {φ ψ : Line} {T : Refs N} {σ : ℝ}


namespace Test
variable (i : Test M)

lemma still_value (ht : Represents u T) :
    lineAt (probe (⟨i,0,.inr rfl⟩ : Attempt M)) u 0 = T i.data i.D i.h i.x := by
  let p : Attempt M := ⟨i,0,.inr rfl⟩
  change u ((probe p).c.run (0+0)) i.D i.h i.x = _
  rw [add_zero,Sample.Path.origin,← ht]
  rfl

lemma along (ht : Represents u T)
    (hu : ∀ g : Field N, ∀ hg : g ∈ M.P.Y i.data ∨ g = 0,
      Simple (lineAt (probe (⟨i,g,hg⟩ : Attempt M)) u) C) :
    Along i.data (M.P.Y i.data) (fun e => T e i.D i.h i.x) C := by
  refine ⟨by dsimp only; rw [← i.still_value ht]; exact (hu 0 (.inr rfl)).val,fun g hg => ?_⟩
  let p : Attempt M := ⟨i,g,.inl hg⟩
  have he : (fun t => T (vary i.data g t) i.D i.h i.x) = lineAt (probe p) u := by
    funext t
    change T ((probe p).c.run t).d i.D i.h i.x = u ((probe p).c.run (0+t)) i.D i.h i.x
    rw [ht,zero_add]
  rw [he]
  exact ⟨(hu g (.inl hg)).diff,(hu g (.inl hg)).der⟩

end Test

lemma weights (P : Product M v) (hv : Calibrated v) :
    UniformWeights M.P.S M.P.Y P.U := by
  obtain ⟨C,hC,hb⟩ := both_logs P hv
  refine ⟨1,one_pos,C,hC,?_⟩
  filter_upwards [RefBuild.small] with h hh d hd D hD x hx
  let i : Test M := ⟨d,hd,D,hD,x,hx,h,hh.1,hh.2.le⟩
  let p := Test.probe (⟨i,0,.inr rfl⟩ : Test.Attempt M)
  constructor
  · have he : p.a = p.c.base := p.c.origin
    have hu := (hb p).1
    rw [he,← family_site P.f p.c.base p.D] at hu
    exact hu
  exact fun k hk => i.along (potentials_eq P k) (fun g hg =>
    (hb (Test.probe ⟨i,g,hg⟩)).2 k hk)

end Corner.Plumb
