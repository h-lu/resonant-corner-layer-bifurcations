module
public import Resonant.Travel.Gradient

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

structure Link (R : Regime ι) (v : Normal) (S : Set (Data N)) (U V : Refs N)
    (a : ℝ) (δ : Line) (B B' : ι → Base N) (D : ι → Set (E N)) (F G : ι → Family N)
    (r : ℝ) (f : Field N) : Prop where
  left : Trial R v S U a δ B D F
  right : Trial R v S V a δ B' D G
  common : ∀ᶠ i in R.l, CommonLowerJets (B i).d (B' i).d (D i)
  pos : 0 < r
  room : ∀ d ∈ S, 4*r < d.r₀
  smooth : ContDiff ℝ ∞ f
  cut : ∀ᶠ i in R.l, SliceCut (B i).d (D i) r (2*r) f

lemma lower_symm {D : Set (E N)} (h : CommonLowerJets d e D) : CommonLowerJets e d D :=
  ⟨h.1,h.2.2.1,h.2.1,fun _ hy k => (h.2.2.2.1 _ hy k).symm,
    fun _ hy k => (h.2.2.2.2 _ hy k).symm⟩

abbrev tube (B : ι → Base N) (D : ι → Set (E N)) (r : ℝ) :=
  fun i => band (B i).d (D i) r

abbrev belt (R : Regime ι) (B : ι → Base N) (D : ι → Set (E N)) :=
  fun i => coreTube (B i).d (D i) (R.h i)

namespace Link
variable (H : Link R v S U V a δ B B' D F G r f)
include H

lemma fits : ∀ᶠ i in R.l, 4*r < (B i).d.r₀ :=
  H.left.mem.mono fun _ hi => H.room _ hi

lemma symm : Link R v S V U a δ B' B D G F r f := by
  refine ⟨H.right,H.left,H.common.mono fun _ hi => lower_symm hi,H.pos,H.room,H.smooth,?_⟩
  filter_upwards [H.common,H.cut,H.right.mem] with i hc hf hi
  exact common_cut hc hf (by linarith [H.room _ hi,H.pos])

lemma support : ∀ᶠ i in R.l, tsupport f ⊆ (B i).d.Ω := by
  filter_upwards [H.cut,H.left.label] with i hf hl
  exact hf.supp.trans (strip_domain (B i).ok hl hf.stop)

lemma tubes : ∀ᶠ i in R.l, tube B D r i = tube B' D r i :=
  H.common.mono fun _ hi => common_tube hi.2.2.2.1 _

lemma along {κ : Type} (A : ι → Set κ) :
    Link (across R A) v S U V a δ (B ∘ Prod.fst) (B' ∘ Prod.fst) (D ∘ Prod.fst)
      (F ∘ Prod.fst) (G ∘ Prod.fst) r f :=
  ⟨H.left.across A,H.right.across A,(range_fst R A).eventually H.common,H.pos,H.room,H.smooth,
    (range_fst R A).eventually H.cut⟩

lemma core (hT : ∀ᶠ i in R.l, T i ⊆ (B i).d.closed)
    (hT' : ∀ᶠ i in R.l, T i ⊆ (B' i).d.closed) :
    Bound R true (fun i => T i ∩ belt R B D i)
      (fun i => potential R B (reference U B D) i - potential R B' (reference V B' D) i) ∧
    Bound R true (fun i => T i ∩ belt R B D i)
      (fun i => drift R U B D i - drift R V B' D i) := by
  have h := H.left.setup.refs.some.core H.right.setup.refs.some
  constructor <;> apply flat_of_nat <;> intro n <;>
    filter_upwards [H.left.mem,H.right.mem,H.common,hT,hT',R.down.eventually (h n)]
      with i hd he hi ht ht' h₁ x hx
  · exact (h₁ _ hd _ he _ hi _ hx.2 (ht hx.1) (ht' hx.1)).1
  exact (h₁ _ hd _ he _ hi _ hx.2 (ht hx.1) (ht' hx.1)).2

end Link

lemma matched (h : Bound R false T W) (h' : Bound R true (fun i => T i ∩ T' i) W)
    (hu : Bound R false T Y) (he : Bound R true (fun i => T i \ T' i) Y) :
    Bound R true T (fun i => W i * Y i) := by
  have h₁ := h'.mul (restricted hu (Eventually.of_forall fun _ => inter_subset_left))
  have h₂ := he.mul_left (restricted h (T' := fun i => T i \ T' i)
    (Eventually.of_forall fun _ => sdiff_subset))
  intro K
  apply over_iff.mpr
  filter_upwards [over_iff.mp (h₁ K),over_iff.mp (h₂ K)] with i hi he x hx
  by_cases ht : x ∈ T' i
  · exact hi x ⟨hx,ht⟩
  exact he x ⟨hx,ht⟩

namespace Link
variable (H : Link R v S U V a δ B B' D F G r f) (M : LowMode R v S U a δ B D F α Y)
include H M

lemma reference_match (hT : ∀ᶠ i in R.l, T i ⊆ (B i).d.closed)
    (hT' : ∀ᶠ i in R.l, T i ⊆ (B' i).d.closed) :
    Bound R true T (fun i =>
      (potential R B (reference U B D) i - potential R B' (reference V B' D) i) * Y i) ∧
    Bound R true T (fun i => (drift R U B D i - drift R V B' D i) * Y i) := by
  have h := H.core hT hT'
  have h₁ := H.left.reference_bound
  have h₂ := H.right.reference_bound
  have hh := restricted M.tail (T' := fun i => T i \ belt R B D i)
    (hT.mono fun _ hi _ hx => ⟨hi hx.1,hx.2⟩)
  exact ⟨matched ((restricted h₁.1 hT).sub (restricted h₂.1 hT')) h.1
    (restricted M.cost hT) hh,matched ((restricted h₁.2 hT).sub (restricted h₂.2 hT')) h.2
      (restricted M.cost hT) hh⟩

lemma match_potential (hT : ∀ᶠ i in R.l, T i ⊆ (B i).d.closed)
    (hT' : ∀ᶠ i in R.l, T i ⊆ (B' i).d.closed) :
    Bound R true T (fun i => (potential R B F i - potential R B' G i)*Y i) := by
  have he := ((restricted H.left.close hT).sub (restricted H.right.close hT')).mul
    (restricted M.cost hT)
  refine (he.add (H.reference_match M hT hT').1).congr ?_
  exact Eventually.of_forall fun _ => by simp only [eval,Pi.mul_apply,Pi.sub_apply]; ring

end Link

end Corner.Travel
