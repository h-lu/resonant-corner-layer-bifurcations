module
public import Resonant.Reading.Inputs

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


namespace SectionPoint
variable (p₀ : SectionPoint M)

def readAt (fast : Bool) (u : Piece N) (z : Input N) :=
  p₀.probe.read u (p₀.step z,p₀.target fast z)

def shiftBox (fast : Bool) (z : Input N) : Lens.Box N :=
  (z.2,(p₀.target fast z).1 - p₀.probe.t,
    (p₀.h^expo)⁻¹ • ((p₀.target fast z).2-p₀.probe.x))

@[simp] lemma shift_zero (fast : Bool) : p₀.shiftBox fast p₀.origin = 0 := by
  rw [shiftBox,target_origin]
  simp [SectionPoint.origin,Spot.point,Probe.t,Probe.x]

lemma recovers (fast : Bool) (u : Piece N) (z : Input N) :
    p₀.readAt fast u z = p₀.probe.view expo u (p₀.shiftBox fast z) := by
  change p₀.probe.read u _ = p₀.probe.read u _
  congr 1
  have ht : 0 < p₀.h^expo := p₀.probe.pow _
  simp [shiftBox,Probe.move,Probe.motion,SectionPoint.step,show p₀.probe.h = p₀.h from rfl,
    smul_inv_smul₀ ht.ne']

end SectionPoint

lemma shift_tame (M : Setup N) (fast : Bool) :
    Tame SectionPoint.origin (fun p : SectionPoint M => p.h^expo • p.shiftBox fast) := by
  have ht := target_tame M fast
  have hu := ht.minus (bounded_const (a := SectionPoint.origin) ht.value)
  have hr : Tame SectionPoint.origin (fun (p : SectionPoint M) _ => p.h^expo) :=
    bounded_const ⟨1,one_pos,fun p => by
      rw [Real.norm_of_nonneg (Real.rpow_pos_of_pos p.pos expo).le]; exact p.probe.shrink expo_pos.le⟩
  have hh := hr.mul (hu.post contDiff_fst)
  refine ((hr.mul (Tame.fixed contDiff_snd (bounded M))).pair
    (hh.pair (hu.post contDiff_snd))).congr fun p => .of_forall fun z => ?_
  have hp : 0 < p.h^expo := p.probe.pow _
  simp [shiftBox,Prod.smul_mk,smul_inv_smul₀ hp.ne',Spot.point,Probe.t,Probe.x]

lemma loss_at (hu : Cost (probe (M := M)) expo A u) (fast : Bool) :
    Loss (fun p : SectionPoint M => p.h^A) (fun p => (p.h^expo)⁻¹)
      SectionPoint.origin (fun p => p.readAt fast u) := by
  have hs : Weighted (fun p : SectionPoint M => p.h^A)
      (fun p => p.shiftBox fast p.origin) (fun p => p.probe.view expo u) := by
    simp_rw [shift_zero]
    exact hu
  have ht (p : SectionPoint M) : 1 ≤ (p.h^expo)⁻¹ :=
    (one_le_inv₀ (p.probe.pow _)).mpr (p.probe.shrink expo_pos.le)
  refine (Loss.pull (F := fun p => p.shiftBox fast) (a := SectionPoint.origin)
    ht hs ?_).congr fun p => .of_forall fun z => p.recovers fast u z
  simp only [inv_inv]
  exact shift_tame M fast


end Corner.Reading
