module
public import Resonant.Common.Estimates

@[expose] public noncomputable section
namespace Corner.Common
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
open scoped ContDiff
open MeasureTheory TopologicalSpace Physical Outside Nonlinear Folds Reduce Crossing Away Isolate RankOne
open scoped RealInnerProductSpace
variable {N : ℕ} {d : Data N} {B : Base N} {x y z : E N} {D : Set (E N)} {U V : Family N}
  {v : Normal} {p u w : Field N} {i j k n M : ℕ} {a b c h r s t L A C θ K T β ε : ℝ}
  {ι κ : Type} {R : Regime ι} {H : ℕ → ℝ} {I : ℕ → ℕ} {σ : ι → ℝ} {flat : Bool}


open Mixed
variable {Z : ι → Stage B} {η : Type} {R' : Regime η} {π : η → ι} {τ : η → ℝ}
namespace Estimates
variable (h₀ : Estimates R Z L A) (hπ : Tendsto π R'.l R.l) (he : ∀ i, R'.h i = R.h (π i))
    (ht : Cost R' true τ)
include h₀ hπ he ht

lemma potential_path (n : ℕ) :
    Path R' τ false n (track (Z ∘ π) R' Stage.pot) := by
  have hm : Path R' τ false n (fun i _ => (Z (π i)).mean) :=
    Run.fixed (pull (σ := π) (S := R') h₀.mean hπ he)
  have hd := (h₀.ref_path hπ he ht n).sub hm
  apply (hd.smul ((Run.const R' τ n (2:ℝ)).mul ((Run.inv_clock (flat_zero ht) n).pow 3))).congr
  filter_upwards [h₀.interval hπ he ht] with i hi
  obtain ⟨ε,hg,h⟩ := hi
  filter_upwards [(time_smooth (R'.h i)).continuous.continuousAt.eventually
    (isOpen_Ioo.eventually_mem (show timeH (R'.h i) (τ i) ∈ Ioo 0 ε from h))] with t hh
  have hs := hg _ hh
  have href : hs.spectrum.base = (Z (π i)).refValue (timeH (R'.h i) t) :=
    ContinuousMap.ext fun x => (hs.spectrum.base_eq x).symm.trans (LogBounds.ref_real hs x)
  change potential (Z (π i)).base (Z (π i)).ref (timeH (R'.h i) t) = _
  rw [hs.potential,Folds.pot,href,div_eq_mul_inv,inv_pow]
  rfl

lemma pot_diff :
    Cost R' true (fun i => (Z (π i)).pot (point R' τ i) - (Z (π i)).pot (R'.h i)) := by
  have hh := flat_drift (f := track (Z ∘ π) R' Stage.pot) ht
    (fun _ h => (h₀.potential_path hπ he h 1).reg)
    (fun _ h => (h₀.potential_path hπ he h 1).deriv.val)
  refine hh.congr ?_
  exact Eventually.of_forall fun _ => by simp only [track,Function.comp_apply,point,time_zero]

lemma freq_diff :
    Cost R' true (fun i => (Z (π i)).freq (point R' τ i) - (Z (π i)).freq (R'.h i)) := by
  refine Cost.of_le (h₀.pot_diff hπ he ht) ?_
  filter_upwards [hπ.eventually h₀.start,h₀.interval hπ he ht] with i hi hh
  obtain ⟨_,hi⟩ := hi
  obtain ⟨ε,hg,h⟩ := hh
  have hr : At (Z (π i)).base (Z (π i)).ref (R'.h i) := by rw [he]; exact hi.reg
  rw [← dist_eq_norm,← dist_eq_norm]
  exact level_dist (hg _ h) hr (Z (π i)).j

lemma freq_flat : Cost R' true (fun i => (Z (π i)).freq (point R' τ i)) := by
  have hi := pull h₀.tiny hπ he
  have hs := (h₀.freq_diff hπ he ht).add (hi.mul (inv_sq R'))
  refine hs.congr ?_
  exact Eventually.of_forall fun i => by
    simp only [Stage.freq,reduced,Stage.val,div_eq_mul_inv,he i,sub_add_cancel]

lemma val_flat : Cost R' true (fun i => (Z (π i)).val (point R' τ i)) := by
  have h := (h₀.freq_flat hπ he ht).mul_left (from_move (flat_zero ht) (mul_time (move (flat_zero ht))))
  exact h.congr (Eventually.of_forall fun i => level_eq _ _ _ _)

end Estimates

end Corner.Common
