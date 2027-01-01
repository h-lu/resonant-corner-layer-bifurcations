module
public import Resonant.CubicDecay.Bounds

@[expose] public noncomputable section
namespace Corner.CubicDecay
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Words
open Away WaveBounds
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {S : Scale} {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {c C h t k a b z x : ℝ} {i j n m l : ℕ} {α β : ℂ}
  {f g u w : Wave} {s r : List Letter} {D : Letter} {p : Orbit.Plane}
  {A : RaySeries.Terms} {d₁ : Data 2} {D₁ : Set (Corner.E 2)}
  {ι : Type} {R : Regime ι} {F G : ι → Wave}
  {K B : Wave → ℝ} {φ : Orbit.Plane → ℂ}


open SupWave
variable {N : ι → ℕ} {Y : ι → Strip.Field} {P : Strip.Field}
  {X : ι → ℂ} {W : ι → Wave} {d : ℕ}

lemma iterate_add (hf : rapidWave f) (hg : rapidWave g) (n : ℕ) :
    dx^[n] (f+g) = dx^[n] f + dx^[n] g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    simp only [Function.iterate_succ_apply,Ripple.add_x hf hg]
    exact ih (dx_rapid hf) (dx_rapid hg)

lemma iterate_star (hf : rapidWave f) (n : ℕ) : dx^[n] (star f) = star (dx^[n] f) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [Function.iterate_succ_apply,Flux.dx_star hf]
    exact ih (dx_rapid hf)

lemma iterate_smul (hf : rapidWave f) (α : ℂ) (n : ℕ) : dx^[n] (α • f) = α • dx^[n] f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [Function.iterate_succ_apply,Ripple.smul_x hf]
    exact ih (dx_rapid hf)

lemma Slow.conjugate (hf : Slow R F) : Slow R (fun i => star (F i)) :=
  fun n => (hf n).conjugate.congr (hf.rapid.mono fun _ hi => iterate_star hi n)

lemma Slow.scaled (hf : Slow R F) (ha : ∀ᶠ i in R.l, ‖X i‖ ≤ 1) :
    Slow R (fun i => X i • F i) :=
  fun n => ((hf n).scaled ha).congr (hf.rapid.mono fun _ hi => iterate_smul hi _ n)

lemma dx_mul (hf : rapidWave f) (hg : rapidWave g) :
    dx (f*g) = dx f * g + f * dx g := by
  funext z x
  exact ((has_dx hf z x).mul (has_dx hg z x)).deriv

lemma Slow.mul (hf : Slow R F) (hg : Slow R G) : Slow R (fun i => F i * G i) := by
  intro n
  induction n generalizing F G with
  | zero => exact hf.base.mul hg.base
  | succ n ih =>
    refine ((ih hf.step hg).add (ih hf hg.step)).congr ?_
    filter_upwards [hf.rapid,hg.rapid] with i hi hj
    rw [Function.iterate_succ_apply,dx_mul hi hj,
      iterate_add (mul_rapid (dx_rapid hi) hj) (mul_rapid hi (dx_rapid hj))]

end Corner.CubicDecay
