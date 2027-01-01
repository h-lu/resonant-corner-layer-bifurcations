module
public import Resonant.Stream.Motion

@[expose] public noncomputable section
namespace Corner.Stream
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 500000
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {F : X → X} {g u : ℝ → X} {K L : ℝ≥0} {a b c r s t : ℝ}
variable {D : Set X} {x y z : X}


structure Regular (F : X → X) (D : Set X) : Prop where
  field : Ready F
  fixed : ∀ g, Path F g → g 0 ∈ D → ∀ t, g t ∈ D
  covers : ∀ g, Path F g → g 0 ∈ D → ∀ᶠ y in 𝓝[D] (g 0), ∃ t : ℝ, |t| < 1 ∧ g t = y
  moving : ∀ x ∈ D, F x ≠ 0

def Together (F : X → X) (x y : X) := ∃ g, Path F g ∧ x ∈ range g ∧ y ∈ range g

lemma Together.trans (H : Ready F) (h : Together F x y) (k : Together F y z) :
    Together F x z := by
  obtain ⟨g,hg,hx,a,ha⟩ := h
  obtain ⟨u,hu,⟨b,hb⟩,hz⟩ := k
  exact ⟨g,hg,hx,(hg.meet hu H (ha.trans hb.symm)).symm ▸ hz⟩

lemma Regular.common [CompleteSpace X] (H : Regular F D) (hc : IsPreconnected D)
    (hx : x ∈ D) (hy : y ∈ D) : Together F x y := by
  refine hc.induction₂ (Together F) ?_ (fun _ _ _ _ _ _ => Together.trans H.field)
    (fun _ _ _ _ ⟨g,hg,hx,hy⟩ => ⟨g,hg,hy,hx⟩) hx hy
  intro x hx
  obtain ⟨g,he,hg⟩ := H.field.exists_path x
  subst x
  filter_upwards [H.covers g hg hx] with y hy
  obtain ⟨t,_,rfl⟩ := hy
  exact ⟨g,hg,mem_range_self 0,mem_range_self t⟩

theorem Regular.full [CompleteSpace X] (H : Regular F D) (hc : IsPreconnected D)
    (hg : Path F g) (hx : g 0 ∈ D) : range g = D := by
  refine Subset.antisymm (range_subset_iff.mpr (H.fixed g hg hx)) ?_
  intro y hy
  obtain ⟨u,hu,⟨t,ht⟩,hy'⟩ := H.common hc hx hy
  rwa [hg.meet hu H.field ht.symm]

lemma Regular.returns (H : Regular F D) (hk : IsCompact D)
    (hg : Path F g) (he : range g = D) : ∃ t > 0, g t = g 0 := by
  obtain ⟨y,hy,σ,hσ,hs⟩ := hk.tendsto_subseq (x := fun n : ℕ => g n)
    (fun n => he ▸ mem_range_self _)
  obtain ⟨a,rfl⟩ := (show y ∈ range g by rwa [he])
  have h₁ : g (0+a) ∈ D := by simpa using hy
  have ht := H.covers _ (hg.translate a) h₁
  rw [zero_add] at ht
  have hu : Tendsto (fun n => g (σ n)) atTop (𝓝[D] (g a)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hs,Eventually.of_forall fun _ => he ▸ mem_range_self _⟩
  have hv : Tendsto (fun n => (σ n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hσ.tendsto_atTop
  obtain ⟨n,⟨b,hb,h⟩,hn⟩ := ((hu.eventually ht).and (hv.eventually (eventually_gt_atTop (a+1)))).exists
  have hp := hg.periodic H.field h.symm 0
  rw [zero_add] at hp
  exact ⟨_,by linarith [(abs_lt.mp hb).2],hp⟩


end Corner.Stream
