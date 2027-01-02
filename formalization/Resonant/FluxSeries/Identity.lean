module
public import Resonant.FluxSeries.Rows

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


lemma part (hv : Calibrated v) (hm : ModelSmooth M) (hb : Envelope.Smooth (betaZero v M))
    (ht : q.t = 1) (hf : rapidWave f) (i : Axis) :
    Flux.part q.h (q.mode f) i =
      q.mode (front M i q.k f + (q.h:ℂ) • back v M i q.k f) := by
  fin_cases i
  · change ((1:ℝ):ℂ) • q.mode f = q.mode (f + (q.h:ℂ) • (0:Wave))
    simp only [Complex.ofReal_one,one_smul,smul_zero,add_zero]
  · change ((1:ℝ):ℂ) • dz (q.mode f) = q.mode (dz f + (q.h:ℂ) • (0:Wave))
    rw [Complex.ofReal_one,one_smul,smul_zero,add_zero,q.dz_mode hf]
  change (q.h:ℂ) • dx (q.mode f) =
    q.mode ((Complex.I*velocity M q.k) • f + (q.h:ℂ) • slow v M q.k f)
  rw [q.dx_mode hb hf,vel hv hm,slow_eq hv ht]
  rfl

def term (S : Scale) (Z : Peel.Entries) (n : ℕ) (q : Window v M) (f : Wave) (i j : Axis) :=
  coef (gap S M i j (Z i j) (n+1)) q (front M j q.k f) +
    (q.h:ℂ) • coef (gap S M i j (Z i j) n) q (back v M j q.k f)

theorem identity (hv : Calibrated v) (hm : ModelSmooth M) (hb : Envelope.Smooth (betaZero v M))
    (ht : q.t = 1) (hf : rapidWave f) (S : Scale) (Z : Peel.Entries) (n : ℕ) (i : Axis) :
    Flux.rowWave S M q.h (q.mode f) i - (q.h:ℂ) • rows Z (n+1) q f i =
      q.mode ((q.h:ℂ) • ∑ j, term S Z n q f i j) := by
  funext z x
  simp only [Pi.sub_apply,Flux.rowWave,part hv hm hb ht hf]
  simp only [rows,distribute,Window.mode,Pi.mul_apply,
    Pi.smul_apply,smul_eq_mul,Finset.sum_apply,Finset.sum_mul,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  have hp : (q.h:ℂ) ≠ 0 := by exact_mod_cast q.pos.ne'
  simp only [term,coef,gap,Peel.divided,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    Complex.ofReal_sub,Complex.ofReal_div]
  field_simp
  ring


end Corner.FluxSeries
