module
public import Resonant.SlowEnergy.Rule

@[expose] public noncomputable section
namespace Corner.SlowEnergy
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Quartic
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {f g w u e : Wave} {a b x y h c r t C A B ε δ ρ η γ z : ℝ} {n m j i k l : ℕ}
  {S : Scale} {σ τ : Bool} {α β : ℂ}
open Strip
open Rungs (Ground weight_nn)
open Words (cell comm slope)
variable {I J : Axis} {F G : Strip.Field} {q s D : ℝ} {p : Plane}

def angle (n : ℕ) (u : Wave) := dx^[n] u

lemma next (u : Wave) (n : ℕ) : angle (n+1) u = dx (angle n u) :=
  Function.iterate_succ_apply' ..

lemma rapid (hu : rapidWave u) (n : ℕ) : rapidWave (angle n u) := by
  induction n with
  | zero => exact hu
  | succ n ih => rw [next]; exact dx_rapid ih

def terms (S : Scale) (M : Cylinder) (h : ℝ) : ℕ → ℕ → Wave → Wave → ℂ
  | 0, k, w, u => change S M h k w u
  | n+1, k, w, u => terms S M h n k w (dx u) + terms S M h n (k+1) w u

lemma transfer (hd : Strip.Valid M h) (S : Scale) (hw : rapidWave w)
    (hu : rapidWave u) (n k : ℕ) :
    terms S M h n k (dx w) u = -terms S M h (n+1) k w u := by
  induction n generalizing k u with
  | zero =>
    rw [terms,terms,terms,terms]
    linear_combination derivative hd hw hu S k
  | succ n ih =>
    rw [terms,ih (dx_rapid hu),ih hu,← neg_add]
    rfl

lemma split (hv : Calibrated v) (hs : S.L.potential = v.lower) (hd : Strip.Valid M h)
    (hw : rapidWave w) (hu : rapidWave u) :
    SlowSpan.form v M h w u = free v S M h w u + change S M h 0 w u := by
  rw [SlowSpan.form,GraphBounds.decompose hv hd hs hw hu,free,GraphBounds.basic,change]
  simp only [delta,Function.iterate_zero_apply,Complex.ofReal_neg]
  ring

theorem equation (hv : Calibrated v) (hs : S.L.potential = v.lower) (hd : Strip.Valid M h)
    (hu : rapidWave u) (hf : rapidWave f)
    (he : ∀ w, rapidWave w → SlowSpan.form v M h w u = bracket w f)
    (n : ℕ) (hw : rapidWave w) :
    free v S M h w (angle n u) = bracket w (angle n f) - terms S M h n 0 w u := by
  induction n generalizing w with
  | zero =>
    rw [terms]
    exact eq_sub_of_add_eq ((split hv hs hd hw hu).symm.trans (he w hw))
  | succ n ih =>
    have ht := ih (dx_rapid hw)
    rw [transfer hd S hw hu] at ht
    have hb : bracket (dx w) (angle n f) + bracket w (dx (angle n f)) = 0 :=
      Words.skew .angle hw (rapid hf _)
    rw [next,next]
    linear_combination invariant hw (rapid hu n) v S M h - ht - hb

end Corner.SlowEnergy
