module
public import Resonant.RaySeries.Diagonal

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


lemma split (he : e 0 = 0) (ha : A 0 = fun _ => Ripple.ground v)
    (P : Powers) (n : ℕ) (k : ℝ) :
    (∑ i ∈ range (n+1+1), reduced P e i k (A (n+1-i) k)) =
      P 0 k (A (n+1) k) + (∑ i ∈ range n, reduced P e (i+1) k (A (n-i) k)) +
      (P (n+1) k (Ripple.ground v) - e (n+1) k • Ripple.ground v) := by
  rw [sum_range_succ,sum_range_succ']
  simp only [Nat.add_sub_add_right,tsub_zero,tsub_self,ha,reduced,he,Pi.zero_apply,zero_smul,
    sub_zero]
  abel

theorem Chain.series {s : ℕ → Stage} (H : Chain v M P D s) :
    Series v M P (waves s) (energy s) := by
  have ha : waves s 0 = fun _ => Ripple.ground v := H.start
  have he : energy s 0 = 0 := H.zero
  refine ⟨fun n => (s n).amp n,fun n => (s n).scalar n,ha,he,fun n k => ?_,fun n q hq => ?_⟩
  · rw [← H.target_eq n]
    exact (H.step n).overlap k
  rw [show waves s (n+1) = (s (n+1)).A (n+1) by rfl,(H.step n).preserve]
  cases n with
  | zero =>
    rw [H.seed,sum_range_one,Nat.sub_zero,ha,reduced,he,Pi.zero_apply,zero_smul,sub_zero]
    exact H.sys.lead.cancel q hq
  | succ n =>
    rw [split he ha,← H.middle n]
    rw [← add_assoc,← add_assoc]
    exact (H.step n).balance q hq

theorem System.all (H : System v M P D) : ∃ A e, Series v M P A e := by
  obtain ⟨s,hs⟩ := H.chain
  exact ⟨_,_,hs.series⟩


end Corner.RaySeries
