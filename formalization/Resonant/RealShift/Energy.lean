module
public import Resonant.RealShift.Trial

@[expose] public noncomputable section
namespace Corner.RealShift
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
open Truncated
variable {T : ℕ → Strip.Field} {W : ℝ → Strip.Field} {R : Axis → Action}
open Flux FluxSeries
variable {G : Axis → Wave} {ε K : ℝ} {y : Meridian.graph S.A} {Y₀ : Axis → H}


lemma limited (hv : Calibrated v) {a : ℝ → ℂ} (ha : Scalar a) :
    Limited (fun q : Window v M => a q.k) := by
  obtain ⟨C,hC,h⟩ := ha.bounded (Passage.pos_low hv.2.2.2.2.1) (b := Passage.high v)
  exact ⟨C,hC,fun q => h _ q.band⟩

lemma sum_limited {ι : Type} (s : Finset ι) {a : ι → Window v M → ℂ}
    (ha : ∀ i, Limited (a i)) : Limited (fun q => ∑ i ∈ s, a i q) := by
  choose C hc h using ha
  refine ⟨(∑ i ∈ s, C i)+1,add_pos_of_nonneg_of_pos
    (Finset.sum_nonneg fun i _ => (hc i).le) one_pos,fun q => ?_⟩
  exact (norm_sum_le ..).trans ((Finset.sum_le_sum (fun i _ => h i q)).trans
    (le_add_of_nonneg_right zero_le_one))

lemma energy (H : Development v M S Z A e) (n : ℕ) :
    ∃ C > 0, ∀ q : Window v M, ‖FluxSeries.correction e (n+1) q‖ ≤ C*q.h^2 := by
  let b := fun i (q : Window v M) => (q.h:ℂ)^i * e (i+1) q.k
  have hh (i : ℕ) : Limited (b i) := (powers_bounded i).mul (limited H.calibrated (H.series.energy _))
  obtain ⟨C,hC,h⟩ := sum_limited (Finset.range n) hh
  refine ⟨C,hC,fun q => ?_⟩
  rw [FluxSeries.correction,Triangular.tail,H.series.first,Pi.zero_apply,zero_add,smul_eq_mul,
    ← mul_assoc,← sq,norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg q.pos.le,mul_comm C]
  exact mul_le_mul_of_nonneg_left (h q) (sq_nonneg _)


end Corner.RealShift
