module
public import Resonant.JetPull.Ball

@[expose] public noncomputable section
namespace Corner.JetPull
open Set Filter Topology Metric MeasureTheory TopologicalSpace Away Mixed Isolate
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 430000
variable {ι X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {x y : X} {f : X → Y} {R : Regime ι} {a w : ι → X} {F : ι → X → Y} {G : ι → Y → Z}
  {n k : ℕ} {b : Bool} {M r h : ℝ}


omit [NormedSpace ℝ X] [NormedSpace ℝ Y]

def Near (R : Regime ι) (a w : ι → X) := Tendsto (fun i => w i - a i) R.l (𝓝 0)

lemma Near.self (R : Regime ι) (a : ι → X) : Near R a a := by simpa only [Near,sub_self] using (tendsto_const_nhds (x := (0:X)) (f := R.l))

lemma Near.trans {u : ι → X} (h : Near R a w) (h' : Near R w u) : Near R a u := by
  unfold Near at *
  simpa only [sub_add_sub_cancel,zero_add] using h'.add h

lemma Near.ball (h : ∀ᶠ i in R.l, w i ∈ closedBall (a i) (R.h i)) : Near R a w := by
  refine squeeze_zero_norm' ?_ R.zero
  filter_upwards [h] with i hi
  rwa [← dist_eq_norm,← mem_closedBall]

lemma Near.control (h : Near R a w) (ha : Cost R false a) : Cost R false w := by
  apply Cost.of_le (Rate.add ha (Rate.const R (a := 1) one_pos.le))
  have ht : Tendsto (fun i => ‖w i - a i‖) R.l (𝓝 0) := by
    simpa only [norm_zero] using Tendsto.norm h
  filter_upwards [ht.eventually (Iic_mem_nhds one_pos)] with i hi
  rw [add_comm]
  exact (sub_le_iff_le_add.mp (norm_sub_norm_le _ _)).trans (add_le_add hi le_rfl)

lemma sqrt_flat {u : ι → ℝ} (hu : Cost R true u) :
    Cost R true (fun i => Real.sqrt (u i)) := by
  intro K
  filter_upwards [hu (K*2),R.pos] with i hi hp
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  refine (Real.sqrt_le_iff.mpr ⟨Real.rpow_nonneg hp.le K,?_⟩)
  rw [← Real.rpow_natCast (R.h i ^ K) 2,← Real.rpow_mul hp.le,Nat.cast_ofNat]
  exact (le_abs_self _).trans hi

lemma pick {P : ι → X → Prop} (h : ∀ᶠ i in R.l, ∃ z, z ∈ closedBall (a i) (R.h i) ∧ P i z) :
    ∃ w, Near R a w ∧ ∀ᶠ i in R.l, P i (w i) := by
  let w := fun i => if H : ∃ z, z ∈ closedBall (a i) (R.h i) ∧ P i z then H.choose else a i
  have hb : ∀ᶠ i in R.l, w i ∈ closedBall (a i) (R.h i) ∧ P i (w i) := by
    filter_upwards [h] with i hi
    rw [show w i = hi.choose from dite_eq_left hi]
    exact hi.choose_spec
  exact ⟨w,Near.ball (hb.mono fun _ hi => hi.1),hb.mono fun _ hi => hi.2⟩

lemma peak [ProperSpace X] {f : ι → X → Y}
    (h : ∀ᶠ i in R.l, ∀ z ∈ closedBall (a i) (R.h i), ContinuousAt (f i) z) :
    ∃ w, Near R a w ∧ ∀ᶠ i in R.l, ∀ z ∈ closedBall (a i) (R.h i), ‖f i z‖ ≤ ‖f i (w i)‖ := by
  apply pick (P := fun i y => ∀ z ∈ closedBall (a i) (R.h i), ‖f i z‖ ≤ ‖f i y‖)
  filter_upwards [h,R.pos] with i hi hp
  obtain ⟨z,hz,he⟩ := (isCompact_closedBall _ _).exists_isMaxOn
    ⟨a i,mem_closedBall_self hp.le⟩ (show ContinuousOn (fun y => ‖f i y‖) _ from
      fun _ hy => (hi _ hy).norm.continuousWithinAt)
  exact ⟨z,hz,fun _ hy => he hy⟩

end Corner.JetPull
