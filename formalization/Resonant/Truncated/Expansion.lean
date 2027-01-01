module
public import Resonant.Truncated.Linear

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


def partialWave (A : RaySeries.Terms) (n : ℕ) (q : Window v M) :=
  Triangular.eval n (q.h:ℂ) (fun i => A i q.k)

def applied (P : RaySeries.Powers) (n : ℕ) (q : Window v M) (f : Wave) :=
  Triangular.eval n (q.h:ℂ) (fun i => P i q.k f)

def product (P : RaySeries.Powers) (A : RaySeries.Terms) (q : Window v M) (i j : ℕ) :=
  P i q.k (A j q.k)

def leftover (P : RaySeries.Powers) (A : RaySeries.Terms) (n : ℕ) (q : Window v M) :=
  Triangular.diagonal (product P A q) n +
    (q.h:ℂ) • Triangular.high (n+1) (q.h:ℂ) (product P A q)

lemma amp (ha : ∀ i, Amplitude (A i)) (n : ℕ) :
    Bundle (v := v) (M := M) (partialWave A n) :=
  Bundle.eval n (a := fun i (q : Window v M) => A i q.k) fun i => .term (ha i)

lemma apply_ok (hp : ∀ i, Operator (P i)) (hx : Bundle X) (n : ℕ) :
    Bundle (fun q => applied P n q (X q)) :=
  Bundle.eval n (a := fun i q => P i q.k (X q)) fun i => hx.act (hp i)

lemma leftover_ok (hp : ∀ i, Operator (P i)) (ha : ∀ i, Amplitude (A i)) (n : ℕ) :
    Bundle (v := v) (M := M) (leftover P A n) := by
  let a := fun i j (q : Window v M) => product P A q i j
  have hh (i j) : Bundle (a i j) := .term ((hp i).apply (ha j))
  exact (Bundle.diagonal hh n).add (.scale step_limit (Bundle.high hh (n+1)))

lemma apply_eval (hp : ∀ i, Operator (P i)) (ha : ∀ i, Amplitude (A i))
    (n : ℕ) (q : Window v M) :
    applied P n q (partialWave A n q) =
      Triangular.eval n (q.h:ℂ) (Triangular.diagonal (product P A q)) +
      (q.h:ℂ)^n • Triangular.high n (q.h:ℂ) (product P A q) := by
  rw [← Triangular.compose]
  unfold applied partialWave
  simp only [(operator_linear (hp _) _).eval (F := fun i => A i q.k)
    (fun i => (ha i).rapid _)]
  rfl


end Corner.Truncated
