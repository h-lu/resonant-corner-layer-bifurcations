module
public import Resonant.Away.Estimates

@[expose] public noncomputable section
namespace Corner.Isolate
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N : ℕ} {d : Data N} {x y : E N} {r C h : ℝ}
open Away
variable {ι : Type} {R : Regime ι} {H : ℕ → ℝ} {L a t : ℝ} {τ : ι → ℝ}
    {Y : Type} [NormedAddCommGroup Y] {u v : ι → Y} {b : Bool}

/-- The quantifier order is important. A single sufficiently large fixed power
works for all sufficiently late centers and all times in the closed window. -/
def short (H : ℕ → ℝ) : Filter (ℕ × ℝ) where
  sets := {s | ∀ᶠ p : ℝ in atTop, ∀ᶠ i in atTop, ∀ t : ℝ, |t| ≤ H i ^ p → (i,t) ∈ s}
  univ_sets := Eventually.of_forall fun _ => Eventually.of_forall fun _ _ _ => trivial
  sets_of_superset := fun h hs => h.mono fun _ hp =>
    hp.mono fun _ hi t ht => hs (hi t ht)
  inter_sets := fun hx hy => (hx.and hy).mono fun _ hp =>
    (hp.1.and hp.2).mono fun _ hi t ht => ⟨hi.1 t ht,hi.2 t ht⟩

lemma short_iff {P : ℕ × ℝ → Prop} :
    (∀ᶠ x in short H, P x) ↔
      ∀ᶠ p : ℝ in atTop, ∀ᶠ i in atTop, ∀ t : ℝ, |t| ≤ H i ^ p → P (i,t) := Iff.rfl

lemma short_fst (H : ℕ → ℝ) : Tendsto Prod.fst (short H) atTop :=
  fun _ h => short_iff.mpr (Eventually.of_forall fun _ =>
    (show ∀ᶠ _ in atTop, _ from h).mono fun _ hi _ _ => hi)

lemma down (hh : Down H) : Tendsto H atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨hh.2.2,Eventually.of_forall hh.1⟩

def regime (hh : Down H) : Regime (ℕ × ℝ) :=
  ⟨short H,fun p => H p.1,(down hh).comp (short_fst H)⟩

lemma short_time (hh : Down H) : Cost (regime hh) true Prod.snd := by
  intro K
  apply short_iff.mpr
  filter_upwards [eventually_ge_atTop K] with p hp
  filter_upwards [hh.2.2.eventually (Iic_mem_nhds zero_lt_one)] with i hi t ht
  exact (Real.norm_eq_abs t).le.trans (ht.trans
    (Real.rpow_le_rpow_of_exponent_ge (hh.1 i) hi hp))

lemma flat_zero (hu : Cost R true u) : Tendsto u R.l (𝓝 0) := by
  apply squeeze_zero_norm' (hu 1)
  simpa only [Real.rpow_one] using R.rpow one_pos

lemma small (hu : Cost R true u) (L : ℝ) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ i in R.l, ‖u i‖ < a * (R.h i)^L := by
  filter_upwards [hu (L+1),R.pos,R.zero.eventually (gt_mem_nhds ha)] with i hi hp hq
  refine hi.trans_lt ?_
  rw [Real.rpow_add_one hp.ne',mul_comm]
  exact mul_lt_mul_of_pos_right hq (by positivity)

lemma flat_at {u' : ℕ → Y} (hf : SeqFlat H (fun i => ‖u' i‖)) (hh : Down H) :
    Cost (regime hh) true (fun p => u' p.1) := by
  intro L
  have ha : 0 < max L 0 + 1 := by positivity
  obtain ⟨c,hc,he⟩ := hf _ ha
  refine (short_fst H).eventually (show ∀ᶠ i in atTop, ‖u' i‖ ≤ H i ^ L from ?_)
  have h' : Tendsto (fun i => c*H i) atTop (𝓝 0) := by simpa using hh.2.2.const_mul c
  filter_upwards [he,h'.eventually (Iic_mem_nhds zero_lt_one),
    hh.2.2.eventually (Iic_mem_nhds zero_lt_one)] with i hi h₁ h₂
  rw [abs_of_nonneg (norm_nonneg _),Real.rpow_add_one (hh.1 i).ne',mul_left_comm] at hi
  exact hi.trans ((mul_le_of_le_one_right (Real.rpow_nonneg (hh.1 i).le _) h₁).trans
    (Real.rpow_le_rpow_of_exponent_ge (hh.1 i) h₂ (le_max_left ..)))


lemma at_center {b₀ : ℕ → ℝ} (hh : Down H) (hf : SeqFlat H b₀) :
    Cost (regime hh) true (fun p => b₀ p.1) := by
  apply flat_at _ hh
  simpa only [Real.norm_eq_abs,SeqFlat,abs_abs] using hf

lemma time_down (ht : Tendsto τ R.l (𝓝 0)) :
    Tendsto (fun i => timeH (R.h i) (τ i)) R.l (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · simpa only [timeH,zero_mul] using R.zero.mul ht.rexp
  exact R.pos.mono fun _ hi => mul_pos hi (Real.exp_pos _)

def move (ht : Tendsto τ R.l (𝓝 0)) : Regime ι :=
  ⟨R.l,fun i => timeH (R.h i) (τ i), time_down ht⟩

lemma constant_bound {c : ι → ℝ} (hc : Tendsto c R.l (𝓝 a)) :
    Cost R false c :=
  Cost.of_le (Rate.const R (show 0 ≤ ‖a‖ + 1 by positivity))
    (hc.norm.eventually (Iic_mem_nhds (lt_add_one _)))

lemma move_rpow (ht : Tendsto τ R.l (𝓝 0)) (a : ℝ) :
    Cost R false (fun i => (move ht).h i ^ a) := by
  have he := (Cost.power R a).mul (constant_bound (ht.rexp.rpow_const (p := a)
    (Or.inl (Real.exp_pos _).ne')))
  exact he.congr (R.pos.mono fun _ hi => Real.mul_rpow hi.le (Real.exp_pos _).le)

lemma from_move (ht : Tendsto τ R.l (𝓝 0)) (hu : Cost (move ht) b u) :
    Cost R b u := by
  cases b with
  | false =>
    obtain ⟨c,hc,a,ha⟩ := (show Variation.Growth _ _ _ from hu)
    apply Cost.of_le ((move_rpow ht a).mul_left (Cost.const R c))
    filter_upwards [ha] with i hi
    exact hi.2.trans (le_abs_self _)
  | true =>
    intro L
    have hx := ht.rexp.rpow_const (p := L+1) (Or.inl (Real.exp_pos _).ne')
    have hq := R.zero.mul hx
    rw [zero_mul] at hq
    filter_upwards [hu (L+1),R.pos,hq.eventually (Iic_mem_nhds zero_lt_one)] with i hi hp he
    refine hi.trans ?_
    change (R.h i * Real.exp (τ i)) ^ (L+1) ≤ _
    rw [Real.mul_rpow hp.le (Real.exp_pos _).le,Real.rpow_add_one hp.ne',mul_assoc]
    exact mul_le_of_le_one_right (by positivity) he

end Corner.Isolate
