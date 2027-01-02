module
public import Resonant.FluxSeries.Mask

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


lemma trunc_eq (T : ℕ → Strip.Field) (n : ℕ) (q : Window v M) (f : Wave) :
    coef (Peel.trunc T n) q f =
      Triangular.eval n (q.h:ℂ) (fun i => f * Envelope.toWave (Peel.flip (T i))) := by
  funext z x
  simp only [coef,Peel.trunc,Envelope.toWave,Peel.flip,Triangular.eval,Finset.sum_apply,
    Pi.mul_apply,Pi.smul_apply,smul_eq_mul,Complex.ofReal_sum,Complex.ofReal_mul,
    Complex.ofReal_pow,Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma trunc_ok (hT : ∀ i, Peel.Symbol (T i)) (hx : Truncated.Bundle X) (n : ℕ) :
    Truncated.Bundle (fun q => coef (Peel.trunc T n) q (X q)) := by
  simp only [trunc_eq]
  exact Truncated.Bundle.eval n (a := fun i q => X q * Envelope.toWave (Peel.flip (T i)))
    fun i => hx.act (symbol (hT i)).op

def gap (S : Scale) (M : Cylinder) (I J : Axis) (T : ℕ → Strip.Field) (n : ℕ) :=
  fun h p => Peel.divided S M I J h p - Peel.trunc T n h p

lemma entry (hv : Calibrated v) (hm : ModelSmooth M) (he : Peel.Entry S M I J T)
    (hx : Truncated.Bundle X) (n : ℕ) :
    Order n (fun q => coef (gap S M I J T n) q (X q)) := by
  refine ((multiply hv (he.rem n) hx).add (cutoff hv hm (trunc_ok he.reg hx n) n)).congr ?_
  intro q _
  funext z x
  simp only [coef,gap,Pi.add_apply,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_one]
  ring


end Corner.FluxSeries
