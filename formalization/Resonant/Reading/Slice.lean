module
public import Resonant.Reading.Fast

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


def lastJet (k : ℕ) (U : X × ℝ → ℝ) (z : X × ℝ) :=
  iteratedDeriv k (fun s => U (z.1,s)) z.2
def zeroJet (k : ℕ) (U : X × ℝ → ℝ) (x : X) := lastJet k U (x,0)

lemma last_bound {a : ι → X × ℝ} {U : ι → X × ℝ → ℝ} (h : Weighted w a U) (k : ℕ) :
    Weighted w a (fun i => lastJet k (U i)) := by
  induction k with
  | zero => exact h.congr fun i => .of_forall fun z => by simp [lastJet]
  | succ k ih =>
    refine (ih.eval (0,1)).congr fun i => ?_
    filter_upwards [((ih.smooth i).of_le (by simp : (1:ℕ∞ω) ≤ ∞)).eventually
      (by simp)] with z hz
    have hd := hz.differentiableAt (by simp)
    rw [in_snd (a := z.1) (b := z.2) hd]
    simp only [lastJet,iteratedDeriv_succ,deriv]

lemma zero_bound [FiniteDimensional ℝ X] {U : ι → X × ℝ → ℝ}
    (h : Weighted w (fun i => (a i,(0:ℝ))) U) (ha : ∃ C > 0, ∀ i, ‖a i‖ ≤ C) (k : ℕ) :
    Weighted w a (fun i => zeroJet k (U i)) :=
  Weighted.comp (a := a) (F := fun _ z => (z,0)) (last_bound h k)
    (Tame.fixed (contDiff_id.prodMk contDiff_const) ha)

lemma zero_smooth {U : X × ℝ → ℝ} (h : ContDiffAt ℝ ∞ U (x,0)) (k : ℕ) :
    ContDiffAt ℝ ∞ (zeroJet k U) x := by
  let V : X → Line := fun z s => U (z,s)
  have hu : ContDiffAt ℝ ∞ (Function.uncurry (rd V k)) (x,0) := by
    induction k with
    | zero => rw [rd_zero]; exact h
    | succ k ih =>
      rw [rd_succ]
      have ht : ContDiffAt ℝ ∞ (Function.uncurry (fun z : X × ℝ => rd V k z.1))
          ((x,0),0) := ih.comp (f := fun z : (X × ℝ) × ℝ => (z.1.1,z.2)) ((x,0),0)
            (contDiffAt_fst.fst.prodMk contDiffAt_snd)
      exact (ht.fderiv (g := Prod.snd) (m := ∞) contDiffAt_snd (by simp)).clm_apply contDiffAt_const
  exact hu.comp (f := fun x => (x,0)) x (contDiffAt_id.prodMk contDiffAt_const)

def extract (i k : ℕ) (U : Input N → ℝ) := zeroJet k (zeroJet i U)

lemma extracted {W : SectionPoint M → ℝ} {f : Sheet M}
    (hf : Weighted W SectionPoint.origin f) (i k : ℕ) :
    Weighted W (fun p => p.q.mark.point) (fun p => extract i k (f p)) := by
  have h := (spots M.P).reindex (fun p : SectionPoint M => p.q.mark)
  exact zero_bound (a := fun p : SectionPoint M => p.q.mark.point)
    (zero_bound (a := fun p : SectionPoint M => (p.q.mark.point,(0:ℝ))) hf
    (h.pair (Tame.const (0:ℝ) _)).value i) h.value k

lemma extract_smooth {U : Input N → ℝ} {z : ℝ × E N}
    (h : ContDiffAt ℝ ∞ U ((z,0),0)) (i k : ℕ) :
    ContDiffAt ℝ ∞ (extract i k U) z := zero_smooth (zero_smooth h i) k


end Corner.Reading
