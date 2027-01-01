module
public import Resonant.RealShift.Energy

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


theorem trial (H : Development v M S Z A e) (n : ℕ) :
    ∃ C > 0, ∀ᶠ q in Ripple.limit v M, q.t = 1 →
      1/2 ≤ waveNorm (FluxSeries.wave A (n+2) q) ^ 2 →
      ∃ a G, |a-q.center| ≤ C*q.h^2 ∧
        Flux.Trial v M S q.h 1 a (C*q.h^(n+2)) (FluxSeries.wave A (n+2) q) G := by
  obtain ⟨B,hB,h⟩ := FluxSeries.trial H n
  obtain ⟨K,hK,hk⟩ := uniform H.calibrated H.model H.beta
    (amp (v := v) (M := M) H.series.amp (n+2))
  obtain ⟨D,hD,hd⟩ := energy H (n+1)
  have hp := factor_pos hK.le
  refine ⟨D+factor K*B,by positivity,?_⟩
  filter_upwards [h,toward.eventually (Strip.valid H.model)] with q hh hv ht hn
  have hT := real_trial H.calibrated H.scale hv (hh ht) (hk q ht) hn
  refine ⟨_,_,?_,enlarge hT ?_⟩
  · rw [add_sub_cancel_left]
    exact ((Complex.abs_re_le_norm _).trans (hd q)).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (sq_nonneg _))
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hD.le) (pow_nonneg q.pos.le _)


end Corner.RealShift
