module
public import Resonant.Sard.Common

/-! Finite-slice transversality for a metrizable parameter space.
Only affine slices of the family are differentiated in parameter directions. -/
public noncomputable section
namespace Corner
open Set Filter Topology Function
set_option autoImplicit false

namespace Slice
variable {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [AddCommGroup Z] [Module ℝ Z]
  [MetricSpace Z] [IsUniformAddGroup Z] [ContinuousSMul ℝ Z]
  {U : Set X} {V : Set Z} {f : X × Z → Y} {K : Z → Set X} {a : Z} {x : X}
variable [CompleteSpace X] [CompleteSpace Y]

lemma regular_dense (ho : IsOpen U) (hp : IsOpen V) (hs : Slices U V f) (hk : Selected U V f K)
    (ht : ∀ a ∈ V, ∀ x ∈ K a, AugmentedOnto f x a) :
    V ⊆ closure (RegularParameters V f K) := by
  intro a ha
  obtain ⟨k,L,hL⟩ := common ho hs hk ha (ht a ha)
  let g := fun b => a + L b
  have hg : Tendsto g (𝓝 0) (𝓝 a) := by
    simpa [g, Pi.add_def] using (continuous_const.add L.continuous : Continuous g).continuousAt
      (x := 0) |>.tendsto
  choose O ho' hO B hb hB using fun x : K a =>
    exceptional hs hk ha x.property (ht a ha _ x.property) (hL _ x.property)
  let I := fun x : K a => (fun y : X => (y,(0 : E k))) ⁻¹' (O x)
  have hio (x) : IsOpen (I x) := (ho' x).preimage (continuous_id.prodMk continuous_const)
  have hcov : K a ⊆ ⋃ x, I x := fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,hO ⟨x,hx⟩⟩
  obtain ⟨T,hT⟩ := (compact hk ha).elim_finite_subcover I hio hcov
  let C := ⋃ i ∈ T, O i
  have hnear : ∀ᶠ b in 𝓝 0, ∀ x ∈ K (g b), (x,b) ∈ C := by
    apply near (R := fun z => z ∈ C) hk hp ha hg
    intro x hx
    obtain ⟨i,hi,hx'⟩ := mem_iUnion₂.mp (hT hx)
    exact ((ho' i).eventually_mem (show (x,(0 : E k)) ∈ O i from hx')).mono
      (fun _ h => mem_iUnion₂.mpr ⟨i,hi,h⟩)
  let D := ⋃ i ∈ T, B i
  have hd : IsNowhereDense D := IsNowhereDense.biUnion (fun i _ => hb i)
  have hfre : ∃ᶠ b in 𝓝 (0 : E k), b ∉ D :=
    mem_closure_iff_frequently.mp ((dense_of_mem_residual (s := Dᶜ) hd.isMeagre) 0)
  apply mem_closure_iff_frequently.mpr
  apply Frequently.filter_mono _ hg
  rw [frequently_map]
  refine (hfre.and_eventually ((hg.eventually (hp.eventually_mem ha)).and hnear)).mono ?_
  rintro b ⟨hgood,hg',hu⟩
  refine ⟨hg',fun x hx => ?_⟩
  obtain ⟨i,hi,hxi⟩ := mem_iUnion₂.mp (hu x hx)
  by_contra hn
  exact hgood (mem_iUnion₂.mpr ⟨i,hi,hB i (x,b) hxi hg' hx hn⟩)

end Slice

/-- Lemma 9.3. Z is a complete metrizable locally convex real vector space. -/
theorem finiteSliceSard {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [TopologicalSpace.SeparableSpace X] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [CompleteSpace Y] [AddCommGroup Z] [Module ℝ Z]
    [MetricSpace Z] [IsUniformAddGroup Z] [CompleteSpace Z] [ContinuousSMul ℝ Z]
    [LocallyConvexSpace ℝ Z] (U : Set X) (V : Set Z) (ho : IsOpen U) (hp : IsOpen V)
    (f : X × Z → Y) (K : Z → Set X) (hs : Slices U V f) (hk : Selected U V f K)
    (ht : ∀ a ∈ V, ∀ x ∈ K a, AugmentedOnto f x a) :
    IsOpen (RegularParameters V f K) ∧ V ⊆ closure (RegularParameters V f K) := by
  exact ⟨Slice.regular_open ho hp hs hk, Slice.regular_dense ho hp hs hk ht⟩

end Corner
