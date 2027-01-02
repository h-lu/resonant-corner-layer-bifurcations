module
public import Resonant.Variation.Growth

@[expose] public noncomputable section
namespace Corner.Away
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {ι : Type} {Y Z : Type} [NormedAddCommGroup Y] [NormedAddCommGroup Z]


structure Regime (ι : Type) where
  l : Filter ι
  h : ι → ℝ
  down : Tendsto h l (𝓝[>] 0)

variable {R : Regime ι} {b : Bool} {A B C : ι → ℝ} {f g : ι → Y} {u : ι → Z}

lemma Regime.pos (R : Regime ι) : ∀ᶠ i in R.l, 0 < R.h i :=
  R.down.eventually eventually_mem_nhdsWithin
lemma Regime.zero (R : Regime ι) : Tendsto R.h R.l (𝓝 0) :=
  R.down.mono_right nhdsWithin_le_nhds
lemma Regime.scale (R : Regime ι) : Variation.Scale R.l R.h :=
  R.pos.and (R.zero.eventually (Iic_mem_nhds zero_lt_one))
lemma Regime.rpow (R : Regime ι) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun i => R.h i ^ a) R.l (𝓝 0) := by
  simpa [Real.zero_rpow ha.ne'] using R.zero.rpow_const (Or.inr ha.le)

def Rate (R : Regime ι) (flat : Bool) (a : ι → ℝ) : Prop :=
  if flat then ∀ K : ℝ, ∀ᶠ i in R.l, a i ≤ R.h i ^ K
  else Variation.Growth R.l R.h a

def Cost (R : Regime ι) (flat : Bool) (u : ι → Y) :=
  Rate R flat (fun i => ‖u i‖)

lemma Rate.mono (h : Rate R b A) (h0 : ∀ᶠ i in R.l, 0 ≤ B i)
    (he : ∀ᶠ i in R.l, B i ≤ A i) : Rate R b B := by
  cases b with
  | false =>
    obtain ⟨c,hc,e,hb⟩ := (show Variation.Growth _ _ A from h)
    exact ⟨c,hc,e,by filter_upwards [h0,he,hb] with i hi h' h'';exact ⟨hi,h'.trans h''.2⟩⟩
  | true =>
    unfold Rate at *
    simp only [ite_true] at *
    exact fun K => (he.and (h K)).mono fun _ hi => hi.1.trans hi.2

lemma Rate.power (R : Regime ι) (a : ℝ) : Rate R false (fun i => R.h i ^ a) := by
  change Variation.Growth _ _ _
  simpa only [one_mul] using Variation.Growth.power R.scale one_pos a

lemma Rate.const (R : Regime ι) {a : ℝ} (ha : 0 ≤ a) : Rate R false (fun _ => a) :=
  Variation.Growth.const ha

lemma Rate.prod (h : Rate R false A) (g : Rate R b B) (hp : ∀ᶠ i in R.l, 0 ≤ B i) :
    Rate R b (fun i => A i * B i) := by
  have h' : Variation.Growth _ _ A := h
  cases b with
  | false => exact h'.mul g R.scale
  | true =>
    obtain ⟨c,hc,a,he⟩ := h'
    have hl : Tendsto (fun i => c * R.h i) R.l (𝓝 0) := by simpa using R.zero.const_mul c
    intro K
    filter_upwards [he,hp,R.pos,hl.eventually (Iic_mem_nhds zero_lt_one),
      g (K-a+1)] with i hi h0 ht h1 hg
    refine (mul_le_mul hi.2 hg h0 (hi.1.trans hi.2)).trans ?_
    rw [mul_assoc,← Real.rpow_add ht,show a+(K-a+1) = K+1 by ring,
      Real.rpow_add_one ht.ne',mul_left_comm]
    exact mul_le_of_le_one_right (by positivity) h1

lemma Rate.add (h : Rate R b A) (g : Rate R b B) : Rate R b (fun i => A i + B i) := by
  cases b with
  | false => exact Variation.Growth.add h g R.scale
  | true =>
    intro K
    filter_upwards [h (K+1),g (K+1),R.pos,R.zero.eventually
      (Iic_mem_nhds (show (0:ℝ) < 1/2 by norm_num))] with i hi hg hp hh
    refine (add_le_add hi hg).trans ?_
    rw [Real.rpow_add_one hp.ne',← mul_add]
    exact mul_le_of_le_one_right (by positivity) (by change R.h i ≤ 1/2 at hh; linarith)


lemma Cost.of_le (h : Rate R b A) (he : ∀ᶠ i in R.l, ‖f i‖ ≤ A i) :
    Cost R b f := h.mono (Eventually.of_forall fun _ => norm_nonneg _) he

lemma Cost.congr (h : Cost R b f) (he : g =ᶠ[R.l] f) : Cost R b g :=
  Cost.of_le h (he.mono fun _ hi => (congrArg norm hi).le)

lemma Cost.add (h : Cost R b f) (g' : Cost R b g) : Cost R b (fun i => f i + g i) :=
  Cost.of_le (Rate.add h g') (Eventually.of_forall fun _ => norm_add_le ..)

lemma Cost.sub (h : Cost R b f) (g' : Cost R b g) : Cost R b (fun i => f i - g i) :=
  Cost.of_le (Rate.add h g') (Eventually.of_forall fun _ => norm_sub_le ..)

lemma Cost.const (R : Regime ι) (v : Y) : Cost R false (fun _ => v) :=
  Rate.const R (norm_nonneg _)

lemma Cost.power (R : Regime ι) (a : ℝ) : Cost R false (fun i => R.h i ^ a) :=
  Cost.of_le (Rate.power R a) (R.pos.mono fun _ hp =>
    (Real.norm_of_nonneg (Real.rpow_nonneg hp.le a)).le)

lemma Cost.h (R : Regime ι) : Cost R false R.h := by
  simpa [Real.rpow_one] using Cost.power R 1

lemma Cost.bounded (h : Cost R b f) : Cost R false f := by
  cases b with
  | false => exact h
  | true => exact Cost.of_le (Rate.power R 0) (h 0)

lemma Cost.clm [NormedSpace ℝ Y] [NormedSpace ℝ Z] (h : Cost R b f) (L : Y →L[ℝ] Z) :
    Cost R b (fun i => L (f i)) :=
  Cost.of_le ((Rate.const R (norm_nonneg L)).prod h (Eventually.of_forall
    fun _ => norm_nonneg _)) (Eventually.of_forall fun _ => L.le_opNorm _)

lemma Cost.smul [NormedSpace ℝ Y] (h : Cost R b f) (hc : Cost R false A) :
    Cost R b (fun i => A i • f i) :=
  Cost.of_le (Rate.prod hc h (Eventually.of_forall fun _ => norm_nonneg _))
    (Eventually.of_forall fun _ => (norm_smul _ _).le)

lemma Cost.mul {E : Type} [NormedRing E] {f g : ι → E}
    (h : Cost R b f) (hg : Cost R false g) : Cost R b (fun i => f i * g i) :=
  Cost.of_le (Rate.prod hg h (Eventually.of_forall fun _ => norm_nonneg _))
    (Eventually.of_forall fun _ => (norm_mul_le ..).trans_eq (mul_comm ..))

lemma Cost.mul_left {E : Type} [NormedRing E] {f g : ι → E}
    (h : Cost R b f) (hg : Cost R false g) : Cost R b (fun i => g i * f i) :=
  Cost.of_le (Rate.prod hg h (Eventually.of_forall fun _ => norm_nonneg _))
    (Eventually.of_forall fun _ => norm_mul_le ..)

lemma Cost.prod (h : Cost R b f) (hu : Cost R b u) :
    Cost R b (fun i => (f i,u i)) :=
  Cost.of_le (Rate.add h hu) (Eventually.of_forall fun _ => by
    rw [Prod.norm_def]; exact max_le (le_add_of_nonneg_right (norm_nonneg _))
      (le_add_of_nonneg_left (norm_nonneg _)))

lemma Cost.zero (R : Regime ι) (b : Bool) : Cost R b (fun _ => (0 : Y)) := by
  cases b with
  | false => exact Cost.const ..
  | true => exact fun K => R.pos.mono fun _ hi => by simp only [norm_zero]; positivity

lemma Cost.pi {κ : Type} [Fintype κ] {f : ι → κ → Y}
    (hf : ∀ j, Cost R b (fun i => f i j)) : Cost R b f := by
  have h (s : Finset κ) : Rate R b (fun i => ∑ j ∈ s, ‖f i j‖) := by
    induction s using Finset.induction_on with
    | empty =>
      simpa only [Finset.sum_empty,Cost,norm_zero] using Cost.zero (Y := Y) R b
    | @insert j s hj ih =>
      simp only [Finset.sum_insert hj]
      exact Rate.add (hf j) ih
  apply Cost.of_le (h Finset.univ)
  exact Eventually.of_forall fun i =>
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j =>
      Finset.single_le_sum (fun k _ => norm_nonneg (f i k)) (Finset.mem_univ j)

end Corner.Away
