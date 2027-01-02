module
public import Resonant.Density.Order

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


lemma relative_error (he : Estimates R S L A) (σ : Bool) :
    Cost (regimeAt R σ) true
      (fun i => (delta R i)⁻¹ • now S R Stage.error (forget i)) := by
  have hr : Cost (boxes R 1) true (now S R Stage.error) := by
    simpa only [iteratedDeriv_zero] using he.err 0
  intro K
  apply order_iff.mpr
  refine Eventually.of_forall fun _ => ?_
  filter_upwards [eventually_ge_atTop (1:ℝ)] with s hs
  refine Eventually.of_forall fun C => ?_
  have hd := hr.smul (inv_power (boxes R 1) C)
  filter_upwards [boxes_iff.mp (hd K),R.scale] with i hi hh t ht _
  exact hi t (ht.trans (Real.rpow_le_rpow_of_exponent_ge hh.1 hh.2 hs))

lemma relative_center (he : Estimates R S L A) (hσ : σ = false) :
    Cost (regimeAt R σ) true
      (fun i => (delta R i)⁻¹ * now S R Stage.val (forget i)) := by
  intro K
  apply order_iff.mpr
  refine Eventually.of_forall fun _ => Eventually.of_forall fun _ =>
    Eventually.of_forall fun C => ?_
  filter_upwards [(he.tiny.mul_left (inv_power R C)) K] with i hi t _ ht
  rw [ht hσ]
  simpa only [now,forget,current,time_zero,delta,regimeAt] using hi

theorem exclusion (he : Estimates R S L A) {Y : ι → Field N}
    (hs : ∀ᶠ i in R.l, Suitable D r (R.h i) (S i) (Y i)) (σ : Bool) :
    ∀ᶠ M : ℕ in atTop, ∀ᶠ s : ℝ in atTop, ∀ᶠ C : ℝ in atTop, ∀ᶠ i in R.l,
      ∀ t : ℝ, |t| ≤ R.h i^s → (σ = false → t = 0) →
        ¬ ∃ w, ‖w‖ ≤ (timeH (R.h i) t)⁻¹ * (3 * timeH (R.h i) t ^ M) ∧
          (direction (S i) (Y i) (timeH (R.h i) t) σ (R.h i^C)).equation σ w := by
  have hd : ∀ᶠ i in (regimeAt R σ).l, 0 < delta R i :=
    (regimeAt R σ).pos.mono fun i hi => Real.rpow_pos_of_pos hi i.2.1
  have hx := rates he hs (T := regimeAt R σ) (π := forget) (σ := σ) (project R σ)
    (fun _ => rfl) hd (amplitude R σ) (relative_error he σ) (relative_center he)
  exact order_iff.mp (hx.uniform (size_flat R σ))

end Corner.Density
