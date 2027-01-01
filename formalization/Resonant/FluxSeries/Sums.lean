module
public import Resonant.FluxSeries.Bound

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


lemma difference (n : ℕ) (α : ℂ) (F G : ℕ → Wave) :
    Triangular.eval n α (fun i => F i - G i) =
      Triangular.eval n α F - Triangular.eval n α G := by
  simp only [Triangular.eval,smul_sub,Finset.sum_sub_distrib]

lemma applied_powers (Z : Peel.Entries) (n : ℕ) (q : Window v M) (f : Wave) :
    applied (powers v M Z) (n+1) q f =
      applied (free v M) (n+1) q f + applied (main v M Z) (n+1) q f -
      (q.h:ℂ) • applied (rear v M Z) n q f := by
  unfold applied
  rw [Triangular.tail,Triangular.tail,Triangular.tail]
  simp only [powers,Pi.add_apply,Pi.sub_apply,difference,Triangular.add,smul_add,smul_sub]
  abel

lemma applied_free (hv : Calibrated v) (hm : ModelSmooth M) (ht : q.t = 1)
    (n : ℕ) (f : Wave) :
    applied (free v M) (n+2) q f =
      q.transfer f + (q.h:ℂ) • ((-(M.ρ:ℂ)^2) • q.slow (q.slow f)) := by
  rw [applied,Triangular.two_terms _ _ _ (fun _ => rfl),free,free,transport_eq hv hm ht,
    Pencil.quadratic,slow_eq hv ht]

def correction (e : RaySeries.Shifts) (n : ℕ) (q : Window v M) :=
  (q.h:ℂ) * Triangular.eval n (q.h:ℂ) (fun i => e i q.k)

lemma reduce (P : RaySeries.Powers) (e : RaySeries.Shifts) (n : ℕ) (q : Window v M) (f : Wave) :
    (q.h:ℂ) • applied (RaySeries.reduced P e) n q f =
      (q.h:ℂ) • applied P n q f - correction e n q • f := by
  unfold applied RaySeries.reduced correction
  rw [difference,smul_sub,mul_smul]
  simp only [Triangular.eval,Finset.sum_smul,smul_smul,smul_eq_mul]


end Corner.FluxSeries
