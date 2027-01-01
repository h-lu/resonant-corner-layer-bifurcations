module
public import Resonant.Truncated.Bundle

@[expose] public noncomputable section
namespace Corner.Truncated
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open Harmonics Ripple Pencil TransportFlow
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {S : Scale} {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {Z : Peel.Entries} {A : RaySeries.Terms} {e : RaySeries.Shifts} {P : RaySeries.Powers}
  {B D : ℝ → Wave} {Q : Action} {i j n m l : ℕ} {h k C b t a z x : ℝ}
  {f g u w : Wave} {q : Window v M} {X Y : Window v M → Wave}
  {d r : Window v M → ℂ} {I J : Axis} {α β : ℂ}


lemma Bundle.exterior (hx : Bundle X) (hv : Calibrated v) (j n : ℕ) :
    ∃ C > 0, ∀ᶠ q in Ripple.limit v M, ∀ z x, Rlog q.h ≤ |z| →
      (1+|z|)^j * ‖X q z x‖ ≤ C * q.h^n := by
  induction hx with
  | term h =>
    obtain ⟨C,hC,h⟩ := h.exterior (Passage.pos_low hv.2.2.2.2.1) (Passage.high v) j n
    exact ⟨C,hC,(toward.eventually h).mono fun q ht => ht _ q.band⟩
  | add _ _ i l =>
    obtain ⟨C,hC,h⟩ := i
    obtain ⟨D,hD,h'⟩ := l
    refine ⟨C+D,by positivity,?_⟩
    filter_upwards [h,h'] with q h₁ h₂ z x hz
    simp only [Pi.add_apply,add_mul]
    exact (mul_le_mul_of_nonneg_left (norm_add_le ..) (by positivity)).trans
      ((mul_add ..).le.trans (add_le_add (h₁ z x hz) (h₂ z x hz)))
  | scale hd _ i =>
    obtain ⟨C,hC,h⟩ := i
    obtain ⟨D,hD,h'⟩ := hd
    refine ⟨D*C,by positivity,?_⟩
    filter_upwards [h] with q h₁ z x hz
    simp only [Pi.smul_apply,smul_eq_mul,norm_mul,mul_left_comm ((1+|z|)^j)]
    rw [mul_assoc _ C]
    exact mul_le_mul (h' _) (h₁ z x hz) (by positivity) hD.le

lemma Bundle.diagonal {a : ℕ → ℕ → Window v M → Wave} (ha : ∀ i j, Bundle (a i j)) (n : ℕ) :
    Bundle (fun q => Triangular.diagonal (fun i j => a i j q) n) :=
  sum _ (a := fun i => a i (n-i)) fun _ _ => ha _ _

lemma Bundle.high {a : ℕ → ℕ → Window v M → Wave} (ha : ∀ i j, Bundle (a i j)) (n : ℕ) :
    Bundle (fun q => Triangular.high n (q.h:ℂ) (fun i j => a i j q)) := by
  let b := fun i j (q : Window v M) => if n ≤ i+j then (q.h:ℂ)^(i+j-n) • a i j q else 0
  have hb (i j) : Bundle (b i j) := by
    by_cases ht : n ≤ i+j
    · unfold b
      simp only [ite_eq_left ht]
      exact .scale (powers_bounded _) (ha i j)
    simpa only [b,ite_eq_right ht] using (Bundle.zero (v := v) (M := M))
  exact sum _ (a := fun i q => ∑ j ∈ Finset.range n, b i j q) fun i _ =>
    sum _ (a := b i) fun _ _ => hb _ _


end Corner.Truncated
