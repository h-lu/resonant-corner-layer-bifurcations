module
public import Resonant.Plumb.Fields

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


/-- Parameters of one closed-space test, before choosing the direction. -/
structure Test (M : Setup N) where
  data : Data N
  member : data ∈ M.P.S
  D : Set (E N)
  label : Label data D
  x : E N
  closed : x ∈ data.closed
  h : ℝ
  pos : 0 < h
  small : h ≤ 1

def Represents (u : Piece N) (F : Refs N) := ∀ (a : Site N) D, F a.d D = u a D

namespace Test
variable {T : Refs N}
abbrev Attempt (M : Setup N) := Trial M.P (data (M := M))

def probe (p : Attempt M) : Probe M :=
  ⟨p.spot member closed,p.index.D,p.index.label,p.index.h,p.index.pos,p.index.small⟩

def test (T : Refs N) (i : Test M) (d : Data N) := T d i.D i.h

lemma run (ht : Represents u T) (p : Attempt M) :
    Function.uncurry (p.field (test T)) = plain (probe p) u := by
  funext z
  exact congrFun (congrFun (ht ((probe p).c.run z.1) p.index.D) p.index.h) z.2

lemma joint (ht : Represents u T) (hu : Cost (id : Probe M → Probe M) L A u) (p : Attempt M) :
    PathSmooth p.index.data.closed (p.field (test T)) := by
  intro t ht' x hx
  rw [run ht p]
  let y : Probe M := ⟨⟨(probe p).c,p.index.member,p.valid,t,ht',x,hx⟩,
    p.index.D,p.index.label,p.index.h,p.index.pos,p.index.small⟩
  exact (hu.smooth y).comp (f := fun z => (p.index.h,z)) (t,x)
    (contDiffAt_const.prodMk contDiffAt_id)

lemma loss (ht : Represents u T) (hu : Cost (id : Probe M → Probe M) expo A u) :
    TrialLoss M.P data Test.x (fun i : Test M => i.h^A) (fun i => (i.h^expo)⁻¹) (test T) := by
  refine ((released hu expo_pos.le).reindex (probe (M := M))).congr ?_
  exact fun p => (run ht p).eventuallyEq

lemma closed_bound (ht : Represents u T) (hu : Cost (id : Probe M → Probe M) expo A u)
    (j : ℕ) : ∃ C > 0, ∀ i : Test M,
      AlongField i.data (M.P.Y i.data) i.data.closed (test T i)
        (fun f => ‖iteratedFDeriv ℝ j f i.x‖) (C*i.h^(A-expo*(j+1:ℝ))) := by
  obtain ⟨C,hC,hb⟩ := (loss ht hu).closed member (joint ht hu) j
  refine ⟨C,hC,fun i => ?_⟩
  have he : C*i.h^(A-expo*(j+1:ℝ)) = C*i.h^A*((i.h^expo)⁻¹)^(j+1) := by
    rw [Real.rpow_sub i.pos,Real.rpow_mul i.pos.le,← Nat.cast_one (R := ℝ),
      ← Nat.cast_add,Real.rpow_natCast,inv_pow,div_eq_mul_inv,mul_assoc]
  rw [he]
  exact hb i

end Test

end Corner.Plumb
