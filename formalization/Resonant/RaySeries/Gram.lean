module
public import Resonant.RaySeries.All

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


lemma right_re {A' : ℝ → Wave} (ha : Amplitude A') (hb : Amplitude B) (k : ℝ) :
    (bracket (A' k) (B k)).re = (bracket (B k) (A' k)).re := by
  rw [← Quartic.bracket_conj (ha.rapid _) (hb.rapid _),Complex.conj_re]

lemma target_im (A : Terms) (n : ℕ) (k : ℝ) : (target A n k).im = 0 := by
  simp [target]

lemma target_re (A : Terms) (n : ℕ) (k : ℝ) :
    (target A n k).re = -(cross A n k).re/2 := by
  simp [target]

lemma Series.overlap (H : Series v M P A e) (n : ℕ) (k : ℝ) :
    (bracket (Ripple.ground v) (A n k)).im = 0 := by
  cases n with
  | zero =>
    have he := congrArg Complex.im (Quartic.bracket_conj ((H.amp 0).rapid k) ((H.amp 0).rapid k))
    rw [Complex.conj_im,H.ground] at he
    rw [H.ground]
    linarith
  | succ n => rw [H.phase,target_im]

theorem Series.gram (H : Series v M P A e) (n : ℕ) (k : ℝ) :
    (∑ i ∈ range (n+1+1), (bracket (A i k) (A (n+1-i) k)).re) = 0 := by
  have he : (cross A n k).re =
      ∑ i ∈ range n, (bracket (A (i+1) k) (A (n-i) k)).re := by
    simp only [cross,Finset.sum_apply,Complex.re_sum]
  rw [sum_range_succ,sum_range_succ']
  simp only [Nat.add_sub_add_right,tsub_zero,tsub_self]
  rw [← he,right_re (H.amp (n+1)) (H.amp 0),H.ground,H.phase,target_re]
  ring


end Corner.RaySeries
