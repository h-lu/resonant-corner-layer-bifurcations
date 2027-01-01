module
public import Resonant.FluxSeries.Bulk

@[expose] public noncomputable section
namespace Corner.RealShift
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
open Flux FluxSeries
variable {G : Axis → Wave} {ε K : ℝ} {y : Meridian.graph S.A} {Y₀ : Axis → H}


structure Sized (u : Wave) (h B : ℝ) : Prop where
  wave : Major u B
  parts : ∀ i, Major (Flux.part h u i) B

lemma value (hv : Calibrated v) (hx : Truncated.Bundle X) :
    ∃ B > 0, ∀ q : Window v M, Major (q.mode (X q)) B := (hx.finite hv).phase_bound Window.unit

lemma component (hv : Calibrated v) (hm : ModelSmooth M)
    (hb : Envelope.Smooth (betaZero v M)) (hx : Truncated.Bundle X) (i : Axis) :
    ∃ B > 0, ∀ q : Window v M, q.t = 1 → Major (Flux.part q.h (q.mode (X q)) i) B := by
  have he := (hx.act (front_ok M i).op).add
    (.scale step_limit (hx.act (back_ok hm hb i).op))
  obtain ⟨B,hB,h⟩ := value hv he
  exact ⟨B,hB,fun q ht => by rw [FluxSeries.part hv hm hb ht (hx.rapid q)]; exact h q⟩

lemma uniform (hv : Calibrated v) (hm : ModelSmooth M)
    (hb : Envelope.Smooth (betaZero v M)) (hx : Truncated.Bundle X) :
    ∃ B > 0, ∀ q : Window v M, q.t = 1 → Sized (q.mode (X q)) q.h B := by
  obtain ⟨A,hA,ha⟩ := value hv hx
  choose B hp h using component hv hm hb hx
  have hh := Finset.sum_pos (fun i _ => hp i) (Finset.univ_nonempty (α := Axis))
  refine ⟨A+∑ i, B i,by positivity,fun q ht =>
    ⟨major_of_le (ha q) (le_add_of_nonneg_right hh.le),fun i => major_of_le (h i q ht) ?_⟩⟩
  exact (Finset.single_le_sum (f := B) (fun j _ => (hp j).le) (Finset.mem_univ i)).trans
    (le_add_of_nonneg_left hA.le)

lemma real_form (hd : Valid M h) (a : ℝ) (y : graph S.A) :
    (⟪y,Corner.Duo.defect (Rungs.family S M h 1 0) a y⟫_ℂ).im = 0 := by
  rw [Rungs.endpoint,Corner.Duo.defect]
  have he := inner_conj_symm (𝕜 := ℂ) y (plus S (operator S M h 0) (-a) y)
  rw [symm_plus (hd.symm S 0)] at he
  have hh := congrArg Complex.im he
  rw [Complex.conj_im] at hh
  linarith


end Corner.RealShift
