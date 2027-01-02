module
public import Resonant.FluxSeries.Divergence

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


lemma central (hv : Calibrated v) (hm : ModelSmooth M) (hb : Envelope.Smooth (betaZero v M))
    (ht : q.t = 1) (hf : rapidWave f) (n : ℕ) :
    Flux.flatWave v M q.h q.center (q.mode f) =
      q.mode (radial v f + (q.h:ℂ) • applied (free v M) (n+2) q f) := by
  rw [q.central hb hf,applied_free hv hm ht,smul_add,smul_smul,smul_smul,
    mul_neg,neg_smul,← add_assoc,← sub_eq_add_neg,pow_two]

lemma total (hv : Calibrated v) (hm : ModelSmooth M) (hb : Envelope.Smooth (betaZero v M))
    (hZ : Peel.Table S M Z) (hx : Truncated.Bundle X) (ht : q.t = 1) (n : ℕ) :
    Flux.total v M q.h 1 q.center (q.mode (X q)) (rows Z (n+2) q (X q)) =
      q.mode (radial v (X q) + (q.h:ℂ) • applied (powers v M Z) (n+2) q (X q) -
        (q.h:ℂ)^(n+2) • ((q.h:ℂ) • rear v M Z (n+1) q.k (X q))) := by
  have hF (i) : rapidWave (flux Z (n+2) q (X q) i) :=
    (flux_ok hm hb hZ hx i (n+2)).rapid q
  rw [Flux.total,central hv hm hb ht (hx.rapid q) n,Complex.ofReal_one,one_mul,
    show rows Z (n+2) q (X q) = fun i => q.mode (flux Z (n+2) q (X q) i) by rfl,
    q.divergence hb hF,← applied_main hv hm hb hZ hx,← applied_rear hv hm hb hZ hx ht,
    delay,applied_powers]
  unfold Window.mode
  rw [← smul_mul_assoc,← add_mul]
  congr 1
  simp only [smul_add,smul_sub]
  rw [smul_comm (q.h:ℂ) ((q.h:ℂ)^(n+2))]
  abel


end Corner.FluxSeries
