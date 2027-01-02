module
public import Resonant.Centers.Law

@[expose] public noncomputable section
namespace Corner.Shapes
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Crossing
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {F : Bool → Line} {f : Revolution} {I K : Set ℝ} {S : ShapeSelection} {T : ShapeBlock} {a b x y h c r s u t C A B ε δ ρ η : ℝ} {n m j i : ℕ}


lemma local_interval (ho : IsOpen I) (hx : x ∈ I) :
    ∃ K, ShapeInterval I K ∧ x ∈ interior K := by
  obtain ⟨a,b,_,hk,hs⟩ := exists_Icc_mem_subset_of_mem_nhds (ho.mem_nhds hx)
  have hu := mem_interior_iff_mem_nhds.mpr hk
  rw [interior_Icc] at hu
  exact ⟨Icc a b,⟨hs,a,b,hu.1.trans hu.2,rfl⟩,mem_interior_iff_mem_nhds.mpr hk⟩

lemma intervals (ho : IsOpen I) (hne : I.Nonempty) :
    ∃ K : ℕ → Set ℝ, (∀ i, ShapeInterval I (K i)) ∧ (⋃ i, interior (K i)) = I := by
  have : Nonempty I := hne.to_subtype
  choose K hK hk using (fun x : I => local_interval ho x.property)
  obtain ⟨k,he⟩ := eq_open_union_nat (fun x : I => interior (K x)) (fun _ => isOpen_interior)
  refine ⟨K ∘ k,fun i => hK _,?_⟩
  simp only [Function.comp_apply,he]
  exact Subset.antisymm (iUnion_subset fun i => interior_subset.trans (hK i).1)
    fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,hk _⟩

def common (I : Set ℝ) (K : ℕ → Set ℝ) (T : ℕ → ShapeBlock) :=
  I \ ⋃ i, (K i \ (T i).good)

lemma full {K : ℕ → Set ℝ} {T : ℕ → ShapeBlock} (I : Set ℝ)
    (ht : ∀ i, Full (K i) (T i).good) : Full I (common I K T) := by
  refine ⟨sdiff_subset,measure_mono_null ?_ (measure_iUnion_null fun i => (ht i).2)⟩
  exact fun x hx => by_contra fun he => hx.2 ⟨hx.1,he⟩

lemma pick {K : ℕ → Set ℝ} {T : ℕ → ShapeBlock} (h : (⋃ i, interior (K i)) = I) :
    ∃ pick : ℝ → ℕ, ∀ ρ ∈ common I K T, ρ ∈ interior (K (pick ρ)) ∧ ρ ∈ (T (pick ρ)).good := by
  have hh (ρ : ℝ) : ∃ i, ρ ∈ common I K T → ρ ∈ interior (K i) ∧ ρ ∈ (T i).good := by
    by_cases hr : ρ ∈ I
    · obtain ⟨i,hi⟩ := mem_iUnion.mp (h.symm ▸ hr : ρ ∈ ⋃ i, interior (K i))
      exact ⟨i,fun hρ => ⟨hi,by_contra fun he =>
        hρ.2 (mem_iUnion.mpr ⟨i,interior_subset hi,he⟩)⟩⟩
    exact ⟨0,fun hρ => (hr hρ.1).elim⟩
  exact Classical.axiomOfChoice hh


end Corner.Shapes
