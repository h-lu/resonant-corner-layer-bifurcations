module
public import Resonant.FluxSeries.Sums

@[expose] public noncomputable section
namespace Corner.FluxSeries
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


lemma row_rapid (hm : ModelSmooth M) (hb : Envelope.Smooth (betaZero v M))
    (hZ : Peel.Table S M Z) (hx : Truncated.Bundle X) (q : Window v M) (i : Axis) (n : ℕ) :
    rapidWave (Pencil.row v M Z i n q.k (X q)) :=
  (hx.act (row_ok hm hb hZ i n).op).rapid q

lemma applied_main (hv : Calibrated v) (hm : ModelSmooth M) (hb : Envelope.Smooth (betaZero v M))
    (hZ : Peel.Table S M Z) (hx : Truncated.Bundle X) (q : Window v M) (n : ℕ) :
    applied (main v M Z) n q (X q) = q.divisor (flux Z n q (X q)) := by
  have hd : Truncated.Linear dz := operator_linear dz_acts.op q.k
  rw [← div_eq hv hm]
  unfold main Pencil.divisor flux applied
  rw [difference,difference,Triangular.smul,hd.eval (row_rapid hm hb hZ hx q 1)]

lemma applied_rear (hv : Calibrated v) (hm : ModelSmooth M) (hb : Envelope.Smooth (betaZero v M))
    (hZ : Peel.Table S M Z) (hx : Truncated.Bundle X) (ht : q.t = 1) (n : ℕ) :
    applied (rear v M Z) n q (X q) = q.slow (flux Z n q (X q) 2) := by
  rw [← slow_eq hv ht]
  exact ((operator_linear (slow_ok hm hb).op q.k).eval (row_rapid hm hb hZ hx q 2) n _).symm

lemma delay (Z : Peel.Entries) (n : ℕ) (q : Window v M) (f : Wave) :
    (q.h:ℂ) • applied (rear v M Z) (n+1) q f =
      (q.h:ℂ) • applied (rear v M Z) n q f +
        (q.h:ℂ)^(n+1) • rear v M Z n q.k f := by
  unfold applied
  rw [Triangular.succ,smul_add,smul_smul,pow_succ']


end Corner.FluxSeries
