module
public import Resonant.ShapeFlow.System

@[expose] public noncomputable section
namespace Corner.ShapeFlow
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 460000
open ShapeODE (Profile Sector Growing Plane)
open ShapePulse (Light)
variable {v : Normal} {P : Revolution} {K I : Set ℝ}
  {a b h t x z r s c C ρ ε δ k : ℝ} {l m n j i : ℕ} {p q : Plane}
  {F G U V : Profile} {X Y : ℝ → Line} {m₀ m₁ : ℤ}
  {A B D W T : Plane → Wave} {d e : Plane → ℂ} {α β : ℂ} {f g w u : Wave}
open ShapeAmp Ripple
open Harmonics.Amplitude (color)
variable {L Q : Action} {W₁ T₁ : Plane → Wave}
open Finset
variable {Z : Powers} {Y₀ : Terms} {E₀ : Energy}

structure Chain (v : Normal) (I : Set ℝ) (Z : Powers) (D : Plane → Wave)
    (s : ℕ → Stage I) : Prop where
  sys : System v I Z D
  start : (s 0).A 0 = fun _ => Ripple.ground v
  zero : (s 0).e 0 = 0
  seed : (s 0).B = D
  step : ∀ n, Stage.Step v Z n (s n) (s (n+1))

lemma System.chain (H : System v I Z D) : ∃ s, Chain v I Z D s := by
  let s₀ : Stage I := ⟨fun _ _ => Ripple.ground v,fun _ => 0,D,
    fun _ => .base H.calibrated I,fun _ => Scalar.const 0,H.lead.seed⟩
  choose next hn using fun n s => Stage.step s H n
  let s : ℕ → Stage I := Nat.rec s₀ next
  exact ⟨s,H,rfl,rfl,rfl,fun n => hn n (s n)⟩

def waves (s : ℕ → Stage I) : Terms := fun i => (s i).A i

def energy (s : ℕ → Stage I) : Energy := fun i => (s i).e i

variable {s : ℕ → Stage I}

namespace Chain

variable (H : Chain v I Z D s)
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


lemma middle (n : ℕ) (p : Plane) :
    (s n).known Z n p =
      ∑ i ∈ range n, higher Z (energy s) i p (waves s (n-i) p) := by
  simp only [Stage.known,Finset.sum_apply]
  apply sum_congr rfl
  intro i hi
  have hl := mem_range.mp hi
  rw [higher,higher,(H.fixed (by omega : i+1 ≤ n)).2,(H.fixed (by omega : n-i ≤ n)).1]

lemma split (n : ℕ) (p : Plane) :
    (∑ i ∈ range (n+1+1), reduced Z (energy s) i p (waves s (n+1-i) p)) =
      mom p • (Z 0 p (waves s (n+1) p) +
        mom p • ((s n).known Z n p + higher Z (s (n+1)).e n p (Ripple.ground v))) := by
  have ha : waves s 0 = fun _ => Ripple.ground v := H.start
  rw [sum_range_succ',sum_range_succ,H.middle,smul_add,smul_add,smul_add,smul_sum,smul_sum]
  simp only [Nat.add_sub_add_right,tsub_zero,tsub_self,ha,reduced]
  rw [add_comm]
  rfl

theorem series : Series v I Z (waves s) (energy s) := by
  have ha : waves s 0 = fun _ => Ripple.ground v := H.start
  refine ⟨fun n => (s n).amp n,fun n => (s n).scalar n,ha,H.zero,fun n p hp => ?_,fun n p hp => ?_⟩
  · rw [← H.target_eq n]
    exact (H.step n).overlap p hp
  rw [show waves s (n+1) = (s (n+1)).A (n+1) by rfl,(H.step n).preserve p hp]
  cases n with
  | zero =>
    rw [H.seed,sum_range_one,Nat.sub_zero,ha,reduced,← smul_add,H.sys.lead.cancel p hp,smul_zero]
  | succ n =>
    rw [H.split,← smul_add,← add_assoc]
    exact congrArg (fun f : Wave => mom p • f) ((H.step n).balance p hp) |>.trans (smul_zero _)

end Chain

theorem System.all (H : System v I Z D) : ∃ A e, Series v I Z A e := by
  obtain ⟨s,hs⟩ := H.chain
  exact ⟨_,_,hs.series⟩

end Corner.ShapeFlow
