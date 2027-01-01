module
public import Resonant.Plumb.Loss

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


def release (p : Probe M) (L : ℝ) (z : ℝ × E N) : Lens.Box N :=
  (0,z.1-p.t,(p.h^L)⁻¹ • (z.2-p.x))

lemma release_tame (b : ι → Probe M) (hL : 0 ≤ L) :
    Tame (fun i => (b i).spot.point) (fun i => (b i).h^L • release (b i) L) := by
  have ht := (spots M.P).reindex (fun i => (b i).spot)
  have hu := ht.minus (bounded_const (a := fun i => (b i).spot.point) ht.value)
  have hr : Tame (fun i => (b i).spot.point) (fun i _ => (b i).h^L) :=
    bounded_const ⟨1,one_pos,fun i => by
      rw [Real.norm_of_nonneg ((b i).pow _).le]; exact (b i).shrink hL⟩
  have hh := hr.mul (hu.post contDiff_fst)
  refine ((Tame.const (0:ℝ) _).pair (hh.pair (hu.post contDiff_snd))).congr fun i =>
    .of_forall fun z => ?_
  simp [release,Prod.smul_mk,smul_inv_smul₀ ((b i).pow L).ne',Spot.point,Probe.t,Probe.x]

def plain (p : Probe M) (u : Piece N) (z : ℝ × E N) :=
  u (p.c.run z.1) p.D p.h z.2

lemma released (h : Cost b L A u) (hL : 0 ≤ L) :
    Loss (fun i => (b i).h^A) (fun i => ((b i).h^L)⁻¹)
      (fun i => (b i).spot.point) (fun i => plain (b i) u) := by
  have hr (i) : release (b i) L (b i).spot.point = 0 := by
    simp [release,Spot.point,Probe.t,Probe.x]
  have hs : Weighted (fun i => (b i).h^A)
      (fun i => release (b i) L (b i).spot.point) (fun i => (b i).view L u) := by
    simp_rw [hr]
    exact h
  have ht (i) : 1 ≤ ((b i).h^L)⁻¹ :=
    (one_le_inv₀ ((b i).pow _)).mpr ((b i).shrink hL)
  refine (Loss.pull (F := fun i => release (b i) L) (a := fun i => (b i).spot.point)
    ht hs ?_).congr fun i => .of_forall fun z => ?_
  · simp only [inv_inv]
    exact release_tame b hL
  simp [plain,Probe.view,Probe.read,Probe.move,Probe.motion,release,
      smul_inv_smul₀ ((b i).pow L).ne']

end Corner.Plumb
