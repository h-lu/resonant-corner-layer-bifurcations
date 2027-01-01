module
public import Resonant.FluxSeries.Total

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


def wave (A : RaySeries.Terms) (n : ℕ) (q : Window v M) := q.mode (partialWave A n q)

def flow (Z : Peel.Entries) (A : RaySeries.Terms) (n : ℕ) (q : Window v M) :=
  rows Z n q (partialWave A n q)

def error (Z : Peel.Entries) (A : RaySeries.Terms) (e : RaySeries.Shifts) (n : ℕ) (q : Window v M) :=
  Flux.total v M q.h 1 q.center (wave A n q) (flow Z A n q) - correction e n q • wave A n q

theorem bulk (H : Pencil.Development v M S Z A e) (n : ℕ) :
    Order (v := v) (M := M) (n+2) (error Z A e (n+2)) := by
  obtain ⟨X,hX,h⟩ := Truncated.effective H (n+1)
  have hA := amp (v := v) (M := M) H.series.amp (n+2)
  have hY := hA.act (rear_ok H.model H.beta H.table (n+1)).op
  refine (Order.bundle H.calibrated (hX.sub (.scale step_limit hY)) (n+2)).mode.congr ?_
  intro q ht
  have he := h q ht
  rw [reduce,← add_sub_assoc] at he
  rw [error,wave,flow,total H.calibrated H.model H.beta H.table hA ht]
  unfold Window.mode
  rw [← smul_mul_assoc,← sub_mul,smul_sub,← he]
  congr 1
  abel

structure ComplexTrial (v : Normal) (M : Cylinder) (S : Scale) (h a ε : ℝ)
    (α : ℂ) (u : Wave) (G : Axis → Wave) : Prop where
  rapid : rapidWave u
  rows : ∀ i, rapidWave (G i)
  bulk : Flux.Major (Flux.total v M h 1 a u G - α • u) ε
  row : ∀ i, Flux.Major (Flux.rowWave S M h u i - (h:ℂ) • G i) ε

theorem trial (H : Pencil.Development v M S Z A e) (n : ℕ) :
    ∃ C > 0, ∀ᶠ q in Ripple.limit v M, q.t = 1 →
      ComplexTrial v M S q.h q.center (C*q.h^(n+2)) (correction e (n+2) q)
        (wave A (n+2) q) (flow Z A (n+2) q) := by
  have hA := amp (v := v) (M := M) H.series.amp (n+2)
  obtain ⟨B,hB,hb⟩ := bulk H n
  obtain ⟨C,hC,hc⟩ := row_bounds H.calibrated H.model H.beta H.table hA (n+1)
  refine ⟨B+C,by positivity,?_⟩
  filter_upwards [hb,hc] with q h₁ h₂ ht
  exact ⟨q.mode_rapid H.beta (hA.rapid q),
    fun i => q.mode_rapid H.beta ((flux_ok H.model H.beta H.table hA i (n+2)).rapid q),
    Flux.major_of_le (h₁ ht) (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC.le)
      (pow_nonneg q.pos.le _)),
    fun i => Flux.major_of_le (h₂ ht i) (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hB.le)
      (pow_nonneg q.pos.le _))⟩


end Corner.FluxSeries
