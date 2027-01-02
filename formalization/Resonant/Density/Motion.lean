module
public import Resonant.Density.Center
public import Resonant.Common.Motion

@[expose] public noncomputable section
namespace Corner.Density
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 550000
open scoped ContDiff
open MeasureTheory TopologicalSpace TauCeti Physical Outside Nonlinear Folds Reduce Away Locality
open scoped RealInnerProductSpace
variable {N : ℕ} {d e : Data N} {B : Base N} {x y : E N} {D : Set (E N)} {p f g φ : Field N}
  {i j n M : ℕ} {a b c k h r s t H₀ C ε L A : ℝ} {u v w z : X B} {H : ℕ → ℝ}
  {v₀ : Normal} {U V : Family N} {σ : Bool}
  {ι : Type} {l : Filter ι}
open Common Crossing RankOne Isolate Recurrence
variable {G : Stage B} {F : Series B v₀ D H L A} {R : Regime ι} {S : ι → Stage B} {K : ℝ}


open Mixed Corner.Germ

lemma profile_path (he : Estimates R S L A) (n : ℕ) :
    Path (narrow R) Prod.snd false n (timed S R currentProfile) := by
  have hm : Path (narrow R) Prod.snd false n (fun i _ => (S i.1).mean) :=
    Run.fixed (pull (σ := Prod.fst) (S := narrow R) he.mean (shrink_fst R) (fun _ => rfl))
  have hd := (he.ref_path (R' := narrow R) (π := Prod.fst)
    (shrink_fst R) (fun _ => rfl) (narrow_var R) n).sub hm
  apply (hd.smul ((Run.const (narrow R) Prod.snd n (2:ℝ)).mul
    (Run.inv_clock (flat_zero (narrow_var R)) n))).congr
  refine Eventually.of_forall fun i => Eventually.of_forall fun t => ?_
  change currentProfile (S i.1) (timeH (R.h i.1) t) = _
  rw [currentProfile,div_eq_mul_inv]
  rfl

variable {Y : ι → Field N}
lemma probe_cost (hs : ∀ᶠ i in R.l, OneSided.Probe B.d D r (R.h i) (Y i)) :
    Cost R false (fun i => sample B (Y i)) := by
  refine Cost.of_le (Cost.const R (1:ℝ)) ?_
  filter_upwards [hs] with i hi
  rw [norm_one,ContinuousMap.norm_le _ zero_le_one]
  intro x
  rw [Real.norm_eq_abs,← read_sample B hi.smooth.continuous.continuousOn x]
  exact hi.small _

lemma signal_drift (he : Estimates R S L A)
    (hy : Cost R false (fun i => sample B (Y i))) :
    Cost (narrow R) true (fun i =>
      signal (S i.1) (Y i.1) (current R i) - signal (S i.1) (Y i.1) (R.h i.1)) := by
  have hg : Path (narrow R) Prod.snd false 1 (fun i _ => sample B (Y i.1)) :=
    Run.fixed (pull (σ := Prod.fst) (S := narrow R) hy (shrink_fst R) (fun _ => rfl))
  have hd := Common.drift (f := fun i t => signal (S i) (Y i) (timeH (R.h i) t))
    ((he.vectors 1).pairing ((profile_path he 1).mul hg))
  simpa only [time_zero] using hd

theorem lower (he : Estimates R S L A)
    (hs : ∀ᶠ i in R.l, Suitable D r (R.h i) (S i) (Y i)) :
    ∀ᶠ i in (narrow R).l, R.h i.1^(2*N+3)/2 ≤ signal (S i.1) (Y i.1) (current R i) := by
  have hd := signal_drift he (probe_cost (B := B) (hs.mono fun _ hi => hi.1))
  filter_upwards [(shrink_fst R).eventually hs,Isolate.small hd (↑(2*N+3:ℕ))
    (show (0:ℝ) < 1/2 by norm_num)] with i hi hh
  change ‖_‖ < 1/2 * R.h i.1 ^ (↑(2*N+3:ℕ):ℝ) at hh
  rw [Real.norm_eq_abs,Real.rpow_natCast] at hh
  linarith only [hi.2,(abs_lt.mp hh).1]

end Corner.Density
