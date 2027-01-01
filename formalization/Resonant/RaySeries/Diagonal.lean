module
public import Resonant.RaySeries.Stage

@[expose] public noncomputable section
namespace Corner.RaySeries
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Envelope Falloff
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {F G U V : ℝ → Line} {f g w u : Wave} {v : Normal} {M : Cylinder}
  {i j n m : ℕ} {k h a t z x b C : ℝ} {l : ℤ} {D B : ℝ → Wave}
  {d : ℝ → ℂ} {α β : ℂ} {r : Line}
open Harmonics Ripple TransportFlow Finset
variable {P : Powers} {A : Terms} {e : Shifts} {q : Window v M}


structure Chain (v : Normal) (M : Cylinder) (P : Powers) (D : ℝ → Wave)
    (s : ℕ → Stage) : Prop where
  sys : System v M P D
  start : (s 0).A 0 = fun _ => Ripple.ground v
  zero : (s 0).e 0 = 0
  seed : (s 0).B = D
  step : ∀ n, Stage.Step v M P n (s n) (s (n+1))

lemma System.chain (H : System v M P D) : ∃ s, Chain v M P D s := by
  let s₀ : Stage := ⟨fun _ _ => Ripple.ground v,fun _ => 0,D,
    fun _ => .base H.calibrated,fun _ => Scalar.const 0,H.lead.seed⟩
  choose next hn using fun n s => Stage.step s H n
  let s : ℕ → Stage := Nat.rec s₀ next
  exact ⟨s,H,rfl,rfl,rfl,fun n => hn n (s n)⟩

def waves (s : ℕ → Stage) : Terms := fun i => (s i).A i

def energy (s : ℕ → Stage) : Shifts := fun i => (s i).e i

variable {s : ℕ → Stage}

namespace Chain

variable (H : Chain v M P D s)
include H

lemma fixed (hi : i ≤ n) :
    (s n).A i = waves s i ∧ (s n).e i = energy s i := by
  induction n, hi using Nat.le_induction with
  | base => exact ⟨rfl,rfl⟩
  | succ n hn ih =>
    exact ⟨((H.step n).same _ hn).trans ih.1,((H.step n).shifts _ hn).trans ih.2⟩

lemma target_eq (n : ℕ) : target (s n).A n = target (waves s) n := by
  have he : cross (s n).A n = cross (waves s) n := by
    apply sum_congr rfl
    intro i hi
    have hl := mem_range.mp hi
    rw [(H.fixed (by omega : i+1 ≤ n)).1,(H.fixed (by omega : n-i ≤ n)).1]
  unfold target
  rw [he]

lemma middle (n : ℕ) (k : ℝ) :
    (s n).known P n k =
      ∑ i ∈ range n, reduced P (energy s) (i+1) k (waves s (n-i) k) := by
  simp only [Stage.known,Finset.sum_apply]
  apply sum_congr rfl
  intro i hi
  have hl := mem_range.mp hi
  rw [reduced,reduced,(H.fixed (by omega : i+1 ≤ n)).2,(H.fixed (by omega : n-i ≤ n)).1]

end Chain


end Corner.RaySeries
