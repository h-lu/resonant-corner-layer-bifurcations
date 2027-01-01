module
public import Resonant.Isolate.Window

@[expose] public noncomputable section
namespace Corner.RankOne
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N : ℕ} {d : Data N} {x y : E N} {r C h : ℝ}
open Away
variable {ι : Type} {R : Regime ι} {H : ℕ → ℝ} {L a t : ℝ} {τ : ι → ℝ}
    {Y : Type} [NormedAddCommGroup Y] {u v : ι → Y} {b : Bool}
open Isolate
variable {ι' : Type} {S : Regime ι'} {σ : ι' → ι}

lemma pull (hu : Cost R b u) (ht : Tendsto σ S.l R.l) (he : ∀ i, S.h i = R.h (σ i)) :
    Cost S b (fun i => u (σ i)) := by
  cases b with
  | true =>
    intro k
    filter_upwards [ht.eventually (hu k)] with i hi
    simpa only [he i] using hi
  | false =>
    obtain ⟨c,hc,k,hk⟩ := (show Variation.Growth _ _ _ from hu)
    refine ⟨c,hc,k,?_⟩
    filter_upwards [ht.eventually hk] with i hi
    simpa only [he i] using hi

variable {Z : Type}
def rangeFilter (R : Regime ι) (A : ι → Set Z) : Filter (ι × Z) where
  sets := {s | ∀ᶠ i in R.l, ∀ x ∈ A i, (i,x) ∈ s}
  univ_sets := Eventually.of_forall fun _ _ _ => trivial
  sets_of_superset := fun h hs => h.mono fun _ hi _ hx => hs (hi _ hx)
  inter_sets := fun hx hy => (hx.and hy).mono fun _ hi _ h => ⟨hi.1 _ h,hi.2 _ h⟩

lemma range_fst (R : Regime ι) (A : ι → Set Z) :
    Tendsto Prod.fst (rangeFilter R A) R.l :=
  fun _ h => (show ∀ᶠ _ in R.l, _ from h).mono fun _ hi _ _ => hi

def across (R : Regime ι) (A : ι → Set Z) : Regime (ι × Z) :=
  ⟨rangeFilter R A,fun i => R.h i.1,R.down.comp (range_fst R A)⟩

lemma over_iff {A : ι → Set Z} {P : ι × Z → Prop} :
    (∀ᶠ x in (across R A).l, P x) ↔ ∀ᶠ i in R.l, ∀ x ∈ A i, P (i,x) := Iff.rfl

def boxes (R : Regime ι) (L : ℝ) := across R (fun i => {x : ℝ | |x| ≤ R.h i ^ L})

lemma boxes_iff {P : ι × ℝ → Prop} :
    (∀ᶠ x in (boxes R L).l, P x) ↔ ∀ᶠ i in R.l, ∀ x : ℝ, |x| ≤ R.h i ^ L → P (i,x) := Iff.rfl

lemma boxes_fst (R : Regime ι) (L : ℝ) : Tendsto Prod.fst (boxes R L).l R.l :=
  range_fst R (fun i => {x : ℝ | |x| ≤ R.h i ^ L})

lemma boxes_at (R : Regime ι) (L : ℝ) :
    ∀ᶠ i in (boxes R L).l, |i.2| ≤ R.h i.1 ^ L :=
  boxes_iff.mpr (Eventually.of_forall fun _ _ h => h)

lemma boxed (hu : Cost R b u) (L : ℝ) :
    Cost (boxes R L) b (fun i => u i.1) := pull hu (boxes_fst R L) (fun _ => rfl)

lemma boxes_small (R : Regime ι) (hL : 0 < L) :
    Tendsto Prod.snd (boxes R L).l (𝓝 (0:ℝ)) :=
  squeeze_zero_norm' (boxes_at R L) ((R.rpow hL).comp (boxes_fst R L))

lemma boxes_cost (R : Regime ι) (L : ℝ) : Cost (boxes R L) false Prod.snd :=
  Cost.of_le (Rate.power (boxes R L) L) (boxes_at R L)


def centers (hh : Down H) : Regime ℕ := ⟨atTop,H,down hh⟩

def shrinking (R : Regime ι) : Filter (ι × ℝ) where
  sets := {s | ∀ᶠ L : ℝ in atTop, s ∈ (boxes R L).l}
  univ_sets := Eventually.of_forall fun _ => univ_mem
  sets_of_superset := fun h hs => h.mono fun _ hi => mem_of_superset hi hs
  inter_sets := fun hx hy => (hx.and hy).mono fun _ hi => inter_mem hi.1 hi.2

lemma shrink_fst (R : Regime ι) : Tendsto Prod.fst (shrinking R) R.l :=
  fun _ h => (show ∀ᶠ _ : ℝ in atTop, _ from Eventually.of_forall fun L => boxes_fst R L h)

def narrow (R : Regime ι) : Regime (ι × ℝ) :=
  ⟨shrinking R,fun i => R.h i.1,R.down.comp (shrink_fst R)⟩

lemma narrow_iff {P : ι × ℝ → Prop} :
    (∀ᶠ x in (narrow R).l, P x) ↔ ∀ᶠ L : ℝ in atTop, ∀ᶠ x in (boxes R L).l, P x :=
  Iff.rfl

lemma narrowed (hu : Cost R b u) : Cost (narrow R) b (fun i => u i.1) :=
  pull hu (shrink_fst R) (fun _ => rfl)

lemma narrow_var (R : Regime ι) : Cost (narrow R) true Prod.snd := by
  intro K
  apply narrow_iff.mpr
  filter_upwards [eventually_ge_atTop K] with L hL
  apply boxes_iff.mpr
  filter_upwards [R.scale] with i hi x hx
  exact (Real.norm_eq_abs x).le.trans (hx.trans
    (Real.rpow_le_rpow_of_exponent_ge hi.1 hi.2 hL))

lemma inv_power (R : Regime ι) (L : ℝ) : Cost R false (fun i => (R.h i ^ L)⁻¹) :=
  (Cost.power R (-L)).congr (R.pos.mono fun _ hi => (Real.rpow_neg hi.le _).symm)

lemma decay_of_cost [NormedSpace ℝ Y] (hu : Cost R false u) :
    ∀ᶠ L : ℝ in atTop, Tendsto (fun i => R.h i ^ L • u i) R.l (𝓝 0) := by
  obtain ⟨C,hc,he⟩ := Variation.Growth.finish hu R.scale
  filter_upwards [eventually_gt_atTop C] with L hL
  have hs := (R.rpow (sub_pos.mpr hL)).const_mul C
  rw [mul_zero] at hs
  apply squeeze_zero_norm' _ hs
  filter_upwards [he,R.pos] with i hi hp
  rw [norm_smul,Real.norm_of_nonneg (Real.rpow_nonneg hp.le L),Real.rpow_sub hp]
  rw [Real.rpow_neg hp.le] at hi
  exact (mul_le_mul_of_nonneg_left hi (Real.rpow_nonneg hp.le L)).trans_eq (by ring)

end Corner.RankOne
