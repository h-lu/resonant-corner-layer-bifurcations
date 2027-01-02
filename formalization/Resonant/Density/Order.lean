module
public import Resonant.Density.Lift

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


/-- First the order of the screen, then the width exponent, then the power
used in the mean perturbation. The starting index may depend on all three. -/
abbrev Entry (ι : Type) := ℕ × ℝ × ι × ℝ

def ordered (R : Regime ι) (σ : Bool) : Filter (Entry ι) where
  sets := {E | ∀ᶠ M : ℕ in atTop, ∀ᶠ s : ℝ in atTop, ∀ᶠ C : ℝ in atTop,
    ∀ᶠ i in R.l, ∀ t : ℝ, |t| ≤ R.h i^s → (σ = false → t = 0) → (M,C,i,t) ∈ E}
  univ_sets := Eventually.of_forall fun _ => Eventually.of_forall fun _ =>
    Eventually.of_forall fun _ => Eventually.of_forall fun _ _ _ _ => trivial
  sets_of_superset := fun h hs => h.mono fun _ hi => hi.mono fun _ hj =>
    hj.mono fun _ hk => hk.mono fun _ hl _ ht he => hs (hl _ ht he)
  inter_sets := fun h k => (h.and k).mono fun _ hi =>
    (hi.1.and hi.2).mono fun _ hj => (hj.1.and hj.2).mono fun _ hk =>
      (hk.1.and hk.2).mono fun _ hl _ ht he => ⟨hl.1 _ ht he,hl.2 _ ht he⟩

abbrev forget (x : Entry ι) := x.2.2

lemma project (R : Regime ι) (σ : Bool) :
    Tendsto forget (ordered R σ) (narrow R).l := by
  intro E he
  have h := narrow_iff.mp (show ∀ᶠ i in (narrow R).l, i ∈ E from he)
  change ∀ᶠ _ : ℕ in atTop, ∀ᶠ s : ℝ in atTop, ∀ᶠ _ : ℝ in atTop,
    ∀ᶠ i in R.l, ∀ t : ℝ, |t| ≤ R.h i^s → (σ = false → t = 0) → (i,t) ∈ E
  exact Eventually.of_forall fun _ => h.mono fun _ hs => Eventually.of_forall fun _ =>
    (boxes_iff.mp hs).mono fun _ hi t ht _ => hi t ht

def regimeAt (R : Regime ι) (σ : Bool) : Regime (Entry ι) :=
  ⟨ordered R σ,fun x => R.h (forget x).1,(narrow R).down.comp (project R σ)⟩

lemma order_iff {P : Entry ι → Prop} :
    (∀ᶠ x in (regimeAt R σ).l, P x) ↔
      ∀ᶠ M : ℕ in atTop, ∀ᶠ s : ℝ in atTop, ∀ᶠ C : ℝ in atTop,
        ∀ᶠ i in R.l, ∀ t : ℝ, |t| ≤ R.h i^s → (σ = false → t = 0) → P (M,C,i,t) := Iff.rfl

def delta (R : Regime ι) (x : Entry ι) := R.h (forget x).1 ^ x.2.1

def windowTime (R : Regime ι) (x : Entry ι) := current R (forget x)

def size (R : Regime ι) (x : Entry ι) :=
  (windowTime R x)⁻¹ * (3 * windowTime R x ^ x.1)

lemma amplitude (R : Regime ι) (σ : Bool) : Cost (regimeAt R σ) true (delta R) := by
  intro K
  apply order_iff.mpr
  refine Eventually.of_forall fun _ => Eventually.of_forall fun _ => ?_
  filter_upwards [eventually_ge_atTop K] with C hC
  filter_upwards [R.scale] with i hi t _ _
  change ‖R.h i ^ C‖ ≤ R.h i^K
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hi.1.le _)]
  exact Real.rpow_le_rpow_of_exponent_ge hi.1 hi.2 hC


lemma size_flat (R : Regime ι) (σ : Bool) : Cost (regimeAt R σ) true (size R) := by
  let T := regimeAt R σ
  have ht : Tendsto (fun x : Entry ι => (forget x).2) T.l (𝓝 0) :=
    (flat_zero (narrow_var R)).comp (project R σ)
  let W := move (R := T) ht
  have hp : Cost W true (fun x => W.h x ^ x.1) := by
    intro K
    have hm : ∀ᶠ x in W.l, K ≤ (x.1:ℝ) := by
      apply (order_iff (R := R) (σ := σ)).mpr
      filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop K)] with M hM
      exact Eventually.of_forall fun _ => Eventually.of_forall fun _ =>
        Eventually.of_forall fun _ _ _ _ => hM
    filter_upwards [W.scale,hm] with x hx hm
    rw [Real.norm_of_nonneg (pow_nonneg hx.1.le _),← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hx.1 hx.2 hm
  exact from_move (R := T) ht ((hp.mul_left (Cost.const W (3:ℝ))).mul_left (Isolate.inv W))

end Corner.Density
