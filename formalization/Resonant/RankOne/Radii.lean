module
public import Resonant.RankOne.Ranges
public import Resonant.RankOne.Model

@[expose] public noncomputable section
namespace Corner.RankOne
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 320000
variable {N : ℕ} {d : Data N} {x y : E N} {r C h : ℝ}
open Physical Nonlinear Folds Reduce Crossing Away Isolate
variable {B : Base N} {f g φ ψ : Field N} {u v w p q z : X B} {U F : Family N}
    {a b c k t ε : ℝ} {i j n : ℕ} {b₀ : Line} {V₀ : ℝ → X B}
variable {ι : Type} {R : Regime ι} {H : ℕ → ℝ} {τ : ι → ℝ} {L A₀ : ℝ}
   {I : ι → ℕ} {V₁ P₁ Q₁ W₁ : ι → X B} {α β κ : ι → ℝ} {flat : Bool}
open Quadratic
variable {s x D : ℝ} {T : Operator B} {A : ι → Operator B} {e : X B} {E₁ : ι → X B}

/-- A fixed power chosen before the solution-class exponent and the time window. -/
structure Size (R : Regime ι) (D : ℝ) (A : ι → Operator B) (V₁ E₁ : ι → X B) : Prop where
  pos : 0 < D
  poly : Cost R false A
  vec : Cost R false V₁
  err : Cost R true E₁
  decay : Tendsto (fun i => R.h i ^ D • A i) R.l (𝓝 0)

lemma choose_size (hA : Cost R false A) (hv : Cost R false V₁) (he : Cost R true E₁) :
    ∀ᶠ D : ℝ in atTop, Size R D A V₁ E₁ := by
  filter_upwards [eventually_gt_atTop (0:ℝ),decay_of_cost hA] with D hp hd
  exact ⟨hp,hA,hv,he,hd⟩

namespace Size
variable (hs : Size R D A V₁ E₁)
include hs

lemma drive_cost :
    Cost (narrow R) true (fun i => drive (A i.1) (V₁ i.1) (E₁ i.1) i.2) :=
  (mult_cost (narrow_var R) (narrowed hs.vec)).sub (narrowed (apply_right hs.poly hs.err))

lemma input_zero :
    Tendsto (fun i : ι × ℝ => input (R.h i.1 ^ D) (A i.1)
      (drive (A i.1) (V₁ i.1) (E₁ i.1) i.2)) (narrow R).l (𝓝 0) :=
  (hs.decay.comp (shrink_fst R)).prodMk_nhds
    (flat_zero (hs.drive_cost.smul (narrowed (inv_power R D))))

lemma valid : ∀ᶠ i in (narrow R).l, Good (R.h i.1 ^ D) (A i.1)
    (drive (A i.1) (V₁ i.1) (E₁ i.1) i.2) :=
  on_input ((narrow R).pos.mono fun _ hi => (Real.rpow_pos_of_pos hi D).ne') hs.input_zero

lemma wave_cost :
    Cost (narrow R) true (fun i => wave (R.h i.1 ^ D) (A i.1) (V₁ i.1) (E₁ i.1) i.2) :=
  Cost.of_le (Rate.prod (Rate.const (narrow R) (show (0:ℝ) ≤ 2 by norm_num))
    hs.drive_cost (Eventually.of_forall fun _ => norm_nonneg _)) (hs.valid.mono fun _ hi => hi.small)
end Size


lemma shrink_bound (R : Regime ι) {m k : ℝ} (hk : k < m) (C : ℝ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ i in R.l, C * R.h i ^ m < c * R.h i ^ k := by
  have ht := (R.rpow (sub_pos.mpr hk)).const_mul C
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds hc),R.pos] with i hi hp
  rw [Real.rpow_sub hp,← mul_div_assoc,div_lt_iff₀ (Real.rpow_pos_of_pos hp _)] at hi
  exact hi

lemma norm_small {Y : Type} [NormedAddCommGroup Y] {f : ι → Y} {l : Filter ι}
    (hf : Tendsto f l (𝓝 0)) (hc : 0 < c) : ∀ᶠ i in l, ‖f i‖ < c :=
  (tendsto_zero_iff_norm_tendsto_zero.mp hf).eventually (gt_mem_nhds hc)

lemma Size.recovers (hs : Size R D A V₁ E₁) {m : ℝ} (hm : D < m) :
    ∀ᶠ i in R.l, ∀ w : X B, ‖w‖ ≤ R.h i ^ m →
      ∀ x : ℝ, FixedGraph (A i) (V₁ i) (E₁ i) x w →
        wave (R.h i ^ D) (A i) (V₁ i) (E₁ i) x = w := by
  obtain ⟨c,hc,he⟩ := uniqueness (𝕜 := ℝ) (A := X B)
  filter_upwards [norm_small (Y := Operator B) hs.decay hc,shrink_bound R hm 1 hc,R.pos] with i hA hw hi w hn x heq
  have hp := Real.rpow_pos_of_pos hi D
  refine he _ hp.ne' _ hA _ ?_ _ heq
  rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hp).le,inv_mul_eq_div,div_lt_iff₀ hp]
  rw [one_mul] at hw
  exact hn.trans_lt hw

lemma captures {m j : ℝ} (R : Regime ι) (B : Base N) (hm : j < m) :
    ∀ᶠ i in R.l, ∀ v w : X B, pair B v v = 1 → ‖w‖ ≤ R.h i ^ m →
      |pair B v w| < R.h i ^ j := by
  filter_upwards [shrink_bound R hm ‖emb B‖ one_pos] with i hi v w hv hw
  have hp := abs_real_inner_le_norm (emb B v) (emb B w)
  rw [pair_one hv,one_mul] at hp
  rw [one_mul] at hi
  exact hp.trans_lt (((emb B).le_opNorm w).trans_lt
    ((mul_le_mul_of_nonneg_left hw (norm_nonneg _)).trans_lt hi))

end Corner.RankOne
