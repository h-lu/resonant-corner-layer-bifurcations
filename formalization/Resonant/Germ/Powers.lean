module
public import Resonant.Germ.Small

@[expose] public noncomputable section
namespace Corner.Germ
open Set Filter Topology Metric
open scoped Classical NNReal ENNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]


open scoped ContDiff
open Away Isolate RankOne
variable {ι : Type} {R : Regime ι} {b : Bool} {u : ι → E} {v : ℝ × ι → E}

def ordered (R : Regime ι) : Filter (ℝ × ι) where
  sets := {s | ∀ᶠ K : ℝ in atTop, ∀ᶠ i in R.l, (K,i) ∈ s}
  univ_sets := Eventually.of_forall fun _ => Eventually.of_forall fun _ => trivial
  sets_of_superset := fun h hs => h.mono fun _ hi => hi.mono fun _ hj => hs hj
  inter_sets := fun hu hv => (hu.and hv).mono fun _ hi =>
    (hi.1.and hi.2).mono fun _ h => ⟨h.1,h.2⟩

lemma ordered_snd (R : Regime ι) : Tendsto Prod.snd (ordered R) R.l :=
  fun _ h => (show ∀ᶠ _ : ℝ in atTop, _ from Eventually.of_forall fun _ => h)

def powers (R : Regime ι) : Regime (ℝ × ι) :=
  ⟨ordered R,fun i => R.h i.2,R.down.comp (ordered_snd R)⟩

def epsilon (R : Regime ι) (i : ℝ × ι) := R.h i.2 ^ i.1

lemma powers_iff {P : ℝ × ι → Prop} :
    (∀ᶠ i in (powers R).l, P i) ↔ ∀ᶠ K : ℝ in atTop, ∀ᶠ w in R.l, P (K,w) :=
  Iff.rfl

omit [NormedSpace ℝ E] in
lemma base_cost (hu : Cost R b u) : Cost (powers R) b (fun i => u i.2) :=
  pull hu (ordered_snd R) (fun _ => rfl)

lemma epsilon_flat (R : Regime ι) : Cost (powers R) true (epsilon R) := by
  intro K
  apply powers_iff.mpr
  filter_upwards [eventually_ge_atTop K] with t ht
  filter_upwards [R.scale] with i hi
  rw [epsilon,Real.norm_of_nonneg (Real.rpow_nonneg hi.1.le _)]
  exact Real.rpow_le_rpow_of_exponent_ge hi.1 hi.2 ht

omit [NormedSpace ℝ E] in
lemma power_flat (hv : ∀ᶠ K : ℝ in atTop, Cost R true (fun i => v (K,i))) :
    Cost (powers R) true v := fun L => powers_iff.mpr (hv.mono fun _ h => h L)

omit [NormedSpace ℝ E] in
lemma negligible (hu : Cost R true u) (k : ℝ) :
    ∀ᶠ i in R.l, ‖u i‖ < R.h i ^ k := by
  simpa only [one_mul] using Isolate.small hu k one_pos

lemma flat_map {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F}
    (hf : ContDiffAt ℝ ω f 0) (hu : Cost R true u) :
    Cost R true (fun i => f (u i) - f 0) :=
  flat_comp hf (flat_zero hu) tendsto_const_nhds (hu.congr (Eventually.of_forall fun _ => sub_zero _))

lemma flat_image {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F}
    (hf : ContDiffAt ℝ ω f 0) (hz : f 0 = 0) (hu : Cost R true u) :
    Cost R true (fun i => f (u i)) := by
  simpa only [hz,sub_zero] using flat_map hf hu

omit [NormedSpace ℝ E] in
lemma neg_cost (hu : Cost R b u) : Cost R b (fun i => -u i) :=
  Cost.of_le hu (Eventually.of_forall fun _ => (norm_neg _).le)

end Corner.Germ
