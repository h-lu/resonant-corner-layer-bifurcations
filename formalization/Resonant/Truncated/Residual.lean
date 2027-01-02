module
public import Resonant.Truncated.Expansion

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


lemma reduced_ops (hp : ∀ i, Operator (P i)) (h : RaySeries.Series v M P A e)
    (i : ℕ) : Operator (RaySeries.reduced P e i) :=
  RaySeries.reduced_op (hp i) (h.energy i)

theorem residual (hv : Calibrated v) (hp : ∀ i, Operator (P i))
    (h : RaySeries.Series v M P A e) (ht : q.t = 1) (n : ℕ) :
    radial v (partialWave A (n+1) q) +
      (q.h:ℂ) • applied (RaySeries.reduced P e) (n+1) q (partialWave A (n+1) q) =
      (q.h:ℂ)^(n+1) • leftover (RaySeries.reduced P e) A n q := by
  rw [apply_eval (reduced_ops hp h) h.amp,partialWave,
    (radial_linear v).eval (F := fun i => A i q.k) (fun i => (h.amp i).rapid _),
    smul_add,← add_assoc,Triangular.cancel, leftover,smul_add,smul_comm (q.h:ℂ)]
  · rw [h.ground,radial_ground hv]
  exact fun i => h.equation i q ht

lemma effective (d : Pencil.Development v M S Z A e) (n : ℕ) :
    ∃ X : Window v M → Wave, Bundle X ∧ ∀ q : Window v M, q.t = 1 →
      radial v (partialWave A (n+1) q) +
        (q.h:ℂ) • applied (RaySeries.reduced (powers v M Z) e) (n+1) q (partialWave A (n+1) q)
        = (q.h:ℂ)^(n+1) • X q := by
  have hp := fun i => (powers_ok d.model d.beta d.table i).op
  exact ⟨_,leftover_ok (reduced_ops hp d.series) d.series.amp n,
    fun _ ht => residual d.calibrated hp d.series ht n⟩


end Corner.Truncated
