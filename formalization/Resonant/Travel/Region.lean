module
public import Resonant.Mobile.Absolute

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

abbrev Bound (R : Regime ι) (flat : Bool) (T : ι → Set (E N)) (Y : ι → Field N) :=
  Cost (across R T) flat (eval Y)

lemma rapidly : Bound R true T Y ↔ FlatOnSet R T Y := by
  unfold FlatOnSet
  simp only [← Real.norm_eq_abs]
  exact Iff.rfl

lemma range_mem (R : Regime ι) (T : ι → Set (E N)) :
    ∀ᶠ p in (across R T).l, p.2 ∈ T p.1 :=
  over_iff.mpr (Eventually.of_forall fun _ _ h => h)

variable {b₀ : Bool}

lemma extend (h : Cost R b₀ α) (T : ι → Set (E N)) :
    Cost (across R T) b₀ (fun p => α p.1) :=
  pull h (range_fst R T) (fun _ => rfl)

lemma restricted (h : Bound R b₀ T Y) (hT : ∀ᶠ i in R.l, T' i ⊆ T i) :
    Bound R b₀ T' Y := by
  have ht : Tendsto id (across R T').l (across R T).l := by
    intro A hA
    change ∀ᶠ i in R.l, ∀ x ∈ T i, (i,x) ∈ A at hA
    change ∀ᶠ i in R.l, ∀ x ∈ T' i, (i,x) ∈ A
    exact (hT.and hA).mono fun _ hi x hx => hi.2 _ (hi.1 hx)
  exact pull h ht (fun _ => rfl)

lemma dominated (ha : Rate R false α)
    (h : ∀ᶠ i in R.l, ∀ x ∈ T i, |Y i x| ≤ α i) : Bound R false T Y := by
  obtain ⟨c,hc,k,hk⟩ := (show Variation.Growth _ _ _ from ha)
  refine Cost.of_le (A := fun p : ι × E N => α p.1) ?_ (over_iff.mpr h)
  exact ⟨c,hc,k,(range_fst R T).eventually hk⟩

lemma constant (hC : 0 ≤ C) (h : ∀ᶠ i in R.l, ∀ x ∈ T i, |Y i x| ≤ C) : Bound R false T Y :=
  dominated (Rate.const R hC) h

lemma scaled (hC : 0 < C) (h : ∀ᶠ i in R.l, ∀ x ∈ T i, R.h i * |Y i x| ≤ C) :
    Bound R false T Y := by
  refine Cost.of_le (extend ((Cost.power R (-1)).mul (Cost.const R C)) T) (over_iff.mpr ?_)
  filter_upwards [h,R.pos] with i hi hp x hx
  change |Y i x| ≤ ‖R.h i ^ (-(1:ℝ)) * C‖
  rw [Real.norm_of_nonneg (by positivity),Real.rpow_neg hp.le,Real.rpow_one,le_inv_mul_iff₀ hp]
  exact hi _ hx

lemma flat_of_nat (h : ∀ n : ℕ, ∀ᶠ i in R.l, ∀ x ∈ T i, |Y i x| ≤ R.h i ^ n) :
    Bound R true T Y := by
  apply rapidly.mpr
  intro K
  obtain ⟨n,hn⟩ := exists_nat_gt K
  filter_upwards [h n,R.scale] with i hi hp x hx
  exact (hi _ hx).trans (by rw [← Real.rpow_natCast]; exact
    Real.rpow_le_rpow_of_exponent_ge hp.1 hp.2 hn.le)


end Corner.Travel
