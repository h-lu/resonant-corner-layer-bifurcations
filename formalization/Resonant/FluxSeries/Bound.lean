module
public import Resonant.FluxSeries.Identity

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


lemma term_order (hv : Calibrated v) (hm : ModelSmooth M) (hb : Envelope.Smooth (betaZero v M))
    (hZ : Peel.Table S M Z) (hx : Truncated.Bundle X) (n : ℕ) (i j : Axis) :
    Order (n+1) (fun q => term S Z n q (X q) i j) :=
  (entry hv hm (hZ i j) (hx.act (front_ok M j).op) (n+1)).add
    (entry hv hm (hZ i j) (hx.act (back_ok hm hb j).op) n).shift

lemma row_order (hv : Calibrated v) (hm : ModelSmooth M) (hb : Envelope.Smooth (betaZero v M))
    (hZ : Peel.Table S M Z) (hx : Truncated.Bundle X) (n : ℕ) (i : Axis) :
    Order (n+2) (fun q => Flux.rowWave S M q.h (q.mode (X q)) i -
      (q.h:ℂ) • rows Z (n+1) q (X q) i) := by
  have he := Order.sum (Y := fun q j => term S Z n q (X q) i j)
    (term_order hv hm hb hZ hx n i)
  exact he.shift.mode.congr fun q ht => identity hv hm hb ht (hx.rapid q) S Z n i

theorem row_bounds (hv : Calibrated v) (hm : ModelSmooth M) (hb : Envelope.Smooth (betaZero v M))
    (hZ : Peel.Table S M Z) (hx : Truncated.Bundle X) (n : ℕ) :
    ∃ C > 0, ∀ᶠ q in Ripple.limit v M, q.t = 1 → ∀ i,
      Flux.Major (Flux.rowWave S M q.h (q.mode (X q)) i -
        (q.h:ℂ) • rows Z (n+1) q (X q) i) (C*q.h^(n+1)) := by
  have h := fun i => (row_order hv hm hb hZ hx n i).relax
  unfold Order at h
  choose C hp he using h
  refine ⟨∑ i, C i,Finset.sum_pos (fun i _ => hp i) Finset.univ_nonempty,?_⟩
  filter_upwards [eventually_all.mpr he] with q hh ht i
  exact Flux.major_of_le (hh i ht) (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (f := C) (fun j _ => (hp j).le) (Finset.mem_univ i)) (pow_nonneg q.pos.le _))


end Corner.FluxSeries
