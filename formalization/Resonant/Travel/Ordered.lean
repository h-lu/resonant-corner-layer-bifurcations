module
public import Resonant.Travel.Integral

@[expose] public noncomputable section
namespace Corner.Travel
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 440000
open Physical Outside Nonlinear Folds Reduce Away Locality RankOne Mobile
variable {N : ℕ} {d e : Data N} {x y z : E N} {u w f g φ ψ : Field N}
  {U V : Refs N} {S : Set (Data N)} {v : Normal} {δ : Line}
  {i j k n : ℕ} {a b c h r s t L K C ε : ℝ}
  {ι : Type} {R : Regime ι} {B B' : ι → Base N} {D T T' : ι → Set (E N)}
  {F G : ι → Family N} {Y W : ι → Field N} {α β : ι → ℝ} {I : ι → ℕ}
variable (H : Link R v S U V a δ B B' D F G r f)
include H

lemma Link.transport (K : ℝ) :
    ∀ᶠ i in R.l, Transport (B i) (B' i) (F i) (G i) a f (R.h i) (R.h i^K) := by
  let A := fun i => {p : ℝ × Field N | p.1 ≤ a ∧ Mode (B i).d (R.h i) (F i (R.h i)) p.1 p.2}
  have M : LowMode (across R A) v S U a δ (B ∘ Prod.fst) (D ∘ Prod.fst) (F ∘ Prod.fst)
      (fun p => p.2.1) (fun p => p.2.2) :=
    ⟨H.left.across A,over_iff.mpr (Eventually.of_forall fun _ _ h => h)⟩
  filter_upwards [over_iff.mp ((H.along A).quasi M K)] with i hi b hb u hu
  exact hi (b,u) ⟨hb,hu⟩

lemma Link.one_sided (hK : 0 < K) :
    ∀ᶠ i in R.l, ∀ j s t, Ordered (B i).d (R.h i) (F i (R.h i)) j s →
      Ordered (B' i).d (R.h i) (G i (R.h i)) j t → s ≤ a → t ≤ s + R.h i^K := by
  filter_upwards [H.left.regular,H.right.regular,H.left.number,R.scale,
    H.transport (K+((N+1:ℕ):ℝ)),H.symm.cut,H.right.label,H.support]
    with i h₁ h₂ hn hp he hf hD hs j s t ho ho' hl
  obtain ⟨A⟩ := resolution (B i) hp.1 h₁.1
  obtain ⟨A'⟩ := resolution (B' i) hp.1 h₂.1
  obtain ⟨k,rfl,rfl⟩ := order_succ A ho
  rw [ordered_unique ho' (order A' k)]
  have ht := Real.rpow_add hp.1 K ((N+1:ℕ):ℝ)
  rw [Real.rpow_natCast] at ht
  exact compare A A' hf hD hs he (Real.rpow_pos_of_pos hp.1 K)
    (Real.rpow_le_one hp.1.le hp.2 hK.le) (pow_le_one₀ hp.1.le hp.2) ht.le hl
    (hn _ k (hl.trans H.left.setup.small))

lemma Link.nearby (K : ℝ) :
    ∀ᶠ i in R.l, Nearby (B i) (B' i) (F i) (G i) (R.h i) a (R.h i^K) := by
  have hk : 0 < max K 1 := lt_max_of_lt_right one_pos
  filter_upwards [H.one_sided hk,H.symm.one_sided hk,R.scale]
    with i hi hj hp j s t h₁ h₂ h
  have h₀ := Real.rpow_le_rpow_of_exponent_ge hp.1 hp.2 (le_max_left K 1)
  have hs := hi j s t h₁ h₂
  have ht := hj j t s h₂ h₁
  rcases min_le_iff.mp h with h|h
  · have hb := hs h
    rcases le_total t a with he|he
    · exact abs_le.mpr (by constructor <;> linarith [ht he])
    exact abs_le.mpr (by constructor <;> linarith [Real.rpow_nonneg hp.1.le K])
  have hb := ht h
  rcases le_total s a with he|he
  · exact abs_le.mpr (by constructor <;> linarith [hs he])
  exact abs_le.mpr (by constructor <;> linarith [Real.rpow_nonneg hp.1.le K])

lemma Link.low (K : ℝ) :
    ∀ᶠ i in R.l, LowClose (B i).d (B' i).d (R.h i) (F i (R.h i)) (G i (R.h i)) a
      (R.h i^K) := by
  filter_upwards [H.nearby K,H.left.regular,H.right.regular,R.pos] with i hi h₁ h₂ hp
  exact hi.low (resolution (B i) hp h₁.1).some (resolution (B' i) hp h₂.1).some


lemma Link.select (hL : 0 < L) :
    ∀ᶠ m in R.l, ∀ i b c, Ordered (B m).d (R.h m) (F m (R.h m)) i b →
    Ordered (B' m).d (R.h m) (G m (R.h m)) i c → min b c ≤ a/2 →
    (SeparatedAt (B m).d (R.h m) (F m (R.h m)) b L ∨
      SeparatedAt (B' m).d (R.h m) (G m (R.h m)) c L) →
    Both (B m).d (B' m).d (R.h m) (F m (R.h m)) (G m (R.h m)) a L i b c := by
  filter_upwards [H.nearby (L+1),H.left.regular,H.right.regular,
    R.pos,(R.rpow hL).eventually (Iic_mem_nhds (half_pos H.left.setup.pos)),R.zero.eventually
      (Iic_mem_nhds (by norm_num : (0:ℝ) < 1/4))] with m he h₁ h₂ hp hr hh i b c ho ho' hl hg
  obtain ⟨A⟩ := resolution (B m) hp h₁.1
  obtain ⟨A'⟩ := resolution (B' m) hp h₂.1
  have ht : R.h m^(L+1) ≤ R.h m^L/4 := by
    rw [Real.rpow_add_one hp.ne',div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left hh (by positivity)
  rcases hg with h|h
  · exact Locality.select A A' he hr ht ho ho' hl h
  exact (Locality.select A' A he.symm hr ht ho' ho (by rwa [min_comm]) h).symm



end Corner.Travel
