module
public import Resonant.FluxSeries.Entry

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


def flux (Z : Peel.Entries) (n : ℕ) (q : Window v M) (f : Wave) (i : Axis) : Wave :=
  applied (Pencil.row v M Z i) n q f

def rows (Z : Peel.Entries) (n : ℕ) (q : Window v M) (f : Wave) (i : Axis) : Wave :=
  q.mode (flux Z n q f i)

lemma flux_ok (hm : ModelSmooth M) (hb : Envelope.Smooth (betaZero v M))
    (hZ : Peel.Table S M Z) (hx : Truncated.Bundle X) (i : Axis) (n : ℕ) :
    Truncated.Bundle (fun q => flux Z n q (X q) i) :=
  apply_ok (fun l => (row_ok hm hb hZ i l).op) hx n

lemma sum_product (Z : Peel.Entries) (R : Axis → Action) (n : ℕ)
    (q : Window v M) (f : Wave) (i : Axis) :
    applied (Pencil.product Z R i) n q f =
      ∑ j, coef (Peel.trunc (Z i j) n) q (R j q.k f) := by
  simp only [applied,Pencil.product,Triangular.eval,Finset.sum_apply,Finset.smul_sum,trunc_eq]
  rw [Finset.sum_comm]

lemma sum_row (Z : Peel.Entries) (n : ℕ) (q : Window v M) (f : Wave) (i : Axis) :
    flux Z (n+1) q f i =
      applied (Pencil.product Z (front M) i) (n+1) q f +
        (q.h:ℂ) • applied (Pencil.product Z (back v M) i) n q f := by
  unfold flux applied
  rw [Triangular.tail,Triangular.tail]
  simp only [Pencil.row,Pi.add_apply,Triangular.add,smul_add,add_assoc]

lemma distribute (Z : Peel.Entries) (n : ℕ) (q : Window v M) (f : Wave) (i : Axis) :
    flux Z (n+1) q f i = ∑ j,
      (coef (Peel.trunc (Z i j) (n+1)) q (front M j q.k f) +
      (q.h:ℂ) • coef (Peel.trunc (Z i j) n) q (back v M j q.k f)) := by
  rw [sum_row,sum_product,sum_product,Finset.smul_sum,Finset.sum_add_distrib]


end Corner.FluxSeries
