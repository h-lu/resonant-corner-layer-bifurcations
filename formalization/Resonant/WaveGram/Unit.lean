module
public import Resonant.WaveGram.Phase

@[expose] public noncomputable section
namespace Corner.WaveGram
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
open Truncated FluxSeries
variable {F G : ℕ → Wave} {U V : ℕ → ℕ → Window v M → ℂ}


def pair (A : RaySeries.Terms) (q : Window v M) (i j : ℕ) := bracket (A i q.k) (A j q.k)

lemma diagonal (H : Development v M S Z A e) (q : Window v M) (n : ℕ) :
    (Triangular.eval (n+1) (q.h:ℂ) (Triangular.diagonal (pair A q))).re = 1 := by
  have he (i : ℕ) : (Triangular.diagonal (pair A q) (i+1)).re = 0 := by
    rw [Triangular.diagonal,Complex.re_sum]
    exact H.series.gram i q.k
  have h₀ : Triangular.diagonal (pair A q) 0 = 1 := by
    simp [Triangular.diagonal,pair,H.series.ground,ground_norm H.calibrated]
  rw [Triangular.eval,Finset.sum_range_succ']
  simp [h₀,← Complex.ofReal_pow,he]

lemma high_limited (hU : ∀ i j, Limited (U i j)) (n : ℕ) :
    Limited (fun q : Window v M => Triangular.high n (q.h:ℂ) (fun i j => U i j q)) := by
  let b := fun i j (q : Window v M) => if n ≤ i+j then (q.h:ℂ)^(i+j-n) • U i j q else 0
  have hb (i j) : Limited (b i j) := by
    by_cases ht : n ≤ i+j
    · unfold b
      simp only [ite_eq_left ht]
      exact (powers_bounded _).mul (hU i j)
    simpa only [b,ite_eq_right ht] using (Limited.const (ι := Window v M) 0)
  exact RealShift.sum_limited _ (a := fun i q => ∑ j ∈ Finset.range n, b i j q) fun i =>
    RealShift.sum_limited _ (a := b i) (hb i)

theorem unit (H : Development v M S Z A e) (n : ℕ) :
    ∃ C > 0, ∀ q : Window v M,
      |waveNorm (FluxSeries.wave A (n+1) q)^2 - 1| ≤ C*q.h^(n+1) := by
  have hh (i j) : Limited (fun q : Window v M => pair A q i j) :=
    RealShift.limited H.calibrated ((H.series.amp i).pair (H.series.amp j))
  obtain ⟨C,hC,h⟩ := high_limited hh (n+1)
  refine ⟨C,hC,fun q => ?_⟩
  have hr := (amp (v := v) (M := M) H.series.amp (n+1)).rapid q
  have hd := Compass.diag hr
  have hs := square (F := fun i => A i q.k) (fun i => (H.series.amp i).rapid _) (n+1) q.h
  have hp : 0 ≤ (bracket (partialWave A (n+1) q) (partialWave A (n+1) q)).re := by
    rw [hd,← Complex.ofReal_pow,Complex.ofReal_re]
    positivity
  rw [FluxSeries.wave,waveNorm,mode_bracket,Real.sq_sqrt hp,partialWave,hs,Complex.add_re,
    show (fun i j => bracket (A i q.k) (A j q.k)) = pair A q by rfl,
    diagonal H q n,add_sub_cancel_left]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg q.pos.le,mul_comm C]
  exact mul_le_mul_of_nonneg_left (h q) (pow_nonneg q.pos.le _)


end Corner.WaveGram
