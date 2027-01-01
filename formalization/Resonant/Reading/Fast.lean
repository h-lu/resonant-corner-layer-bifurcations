module
public import Resonant.Reading.Remainder
public import Resonant.Reference.Expansion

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


def high (P : Product M v) (l k : ℕ) : Sheet M :=
  readSymbol true (Gauge.tail P.R l) (l+1) +
    (fun p z => ∑ i ∈ Finset.Ico (l+1) (k+1), readSymbol true (layerSheet P i) i p z)

lemma high_bound (P : Product M v) (l k : ℕ) :
    Weighted (bracket (l+1) (l+2)) SectionPoint.origin (high P l k) := by
  refine (rest_bound P l).plus (Weighted.sum (B := fun i => readSymbol true (layerSheet P i) i)
    (bracket_pos _ _) fun i hi => (layer_bound P true i i).mono ?_)
  exact bracket_le (Finset.mem_Ico.mp hi).1 ((index_bound i).trans (by omega))

def expanded (P : Product M v) (l : ℕ) : Sheet M := fun p z =>
  let a := p.c.run z.1.1.1
  jetError a.d (P.f a p.D) (P.R.center a p.D) l (p.step z) (p.footAt z) (p.param true z)

lemma high_value (P : Product M v) (l k : ℕ) (p : SectionPoint M) (z : Input N) :
    let a := p.c.run z.1.1.1
    high P l k p z = highTerms a.tube (P.R.layer a p.D) l k
      (p.step z,p.footAt z,p.param true z) := by
  simp only [high,highTerms,Pi.add_apply,Finset.sum_apply]
  rfl

lemma expanded_eq (P : Product M v) (hv : Calibrated v) (hl : l ≤ k) (p : SectionPoint M) :
    expanded P l p =ᶠ[𝓝 p.origin] p.readAt true (remainder P k (-1)) +
      high P l k p + (p.readAt true (remainder P k (-1)) + high P l k p) := by
  filter_upwards [near_surface p true] with z hz
  let a := p.c.run z.1.1.1
  have hw := P.R.tube hv a (D := p.D) p.q.label
  have hh := hw.physicalJet_eq (y := p.footAt z) (s := p.param true z) a.valid hz.1
    (p.positive z) hz.2 hl (P.f a p.D)
  have hu : p.readAt true (remainder P k (-1)) z =
      observe a.d .fast (divTail a.d a.tube (P.R.layer a p.D) (P.f a p.D) k)
        (p.step z,p.footAt z,p.param true z) := by
    rw [readAt,Probe.read,at_target p z hz.1]
    rfl
  simp only [Pi.add_apply,hu,high_value,← two_mul]
  exact hh

lemma expanded_bound (P : Product M v) (hv : Calibrated v) (l : ℕ) :
    Weighted (bracket (l+1) (l+2)) SectionPoint.origin (expanded P l) := by
  refine combine (fast := true) (bracket_pos _ _) fun n => ?_
  let k := l+2*n
  have hk : l ≤ k := by unfold k; omega
  refine ⟨-1+(k+2),Lens.coeff 2 * remainder P k (-1),fun p z => 2*high P l k p z,
    (remainder_bound P hv k (-1)).scalar 2,(high_bound P l k).scalar 2,fun p => ?_,fun p => ?_⟩
  · have he : (l:ℝ)+1 ≤ -1+((k:ℝ)+2)-expo*n := by
      unfold k expo
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hu := Real.rpow_le_rpow_of_exponent_ge p.pos p.small he
    rw [← Nat.cast_add_one,Real.rpow_natCast] at hu
    exact hu.trans (le_mul_of_one_le_right (pow_nonneg p.pos.le _) (by
      simpa [br] using br_mono (show (0:ℤ) ≤ l+2 by omega) p.s))
  filter_upwards [expanded_eq P hv hk p] with z hz
  rw [hz]
  change (_ + _) + (_ + _) = 2 * p.readAt true (remainder P k (-1)) z + 2*high P l k p z
  ring


end Corner.Reading
