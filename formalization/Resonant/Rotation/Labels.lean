module
public import Resonant.Rotation.Tube

@[expose] public noncomputable section
namespace Corner.Rotation
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 480000
open PairAxes (Axes standard)
variable {k j n m : ℕ} {x y z : E (k+1+j)} {a b c : E (k+1)} {e w : E (j+1)}
  {p q : Field (k+1)} {d : Data (k+1)} {D : Set (E (k+1))}
  {r s t h R : ℝ} {v : Normal}

lemma components (hp : HalfSpace d) (hj : 1 ≤ j)
    (hx : x ∈ (rotated d j r).surface) :
    connectedComponentIn (rotated d j r).surface x =
      quotient (k+1) j ⁻¹' connectedComponentIn d.surface (quotient (k+1) j x) := by
  rw [surface hp] at hx ⊢
  have hx' : quotient (k+1) j x ∈ d.surface := hx
  apply Subset.antisymm
  · have hm := mem_connectedComponentIn hx
    have ht : quotient (k+1) j ''
        connectedComponentIn (quotient (k+1) j ⁻¹' d.surface) x ⊆ d.surface :=
      image_subset_iff.mpr (connectedComponentIn_subset _ _)
    exact image_subset_iff.mp ((isPreconnected_connectedComponentIn.image _
      (continuous k j).continuousOn).subset_connectedComponentIn (mem_image_of_mem _ hm) ht)
  have hc := connected hp ((connectedComponentIn_subset d.surface (quotient (k+1) j x)).trans (show d.surface ⊆ d.closed from fun _ h => h.1))
    ⟨⟨_,mem_connectedComponentIn hx'⟩,isPreconnected_connectedComponentIn⟩ hj
  exact hc.isPreconnected.subset_connectedComponentIn (mem_connectedComponentIn hx')
    (preimage_mono (connectedComponentIn_subset _ _))

lemma image_label {F : Set (E (k+1+j))} (hp : HalfSpace d) (hj : 1 ≤ j)
    (hf : Label (rotated d j r) F) : Label d (quotient (k+1) j '' F) := by
  have hh := hf.1
  rw [surface hp] at hh
  refine ⟨image_subset_iff.mpr hh,?_⟩
  rintro _ ⟨x,hx,rfl⟩ b hb
  have ht : b ∈ d.surface := connectedComponentIn_subset _ _ hb
  have he := section_eq (pole_norm j) (hp _ ht.1).le
  refine ⟨ray (pole j) b,hf.2 x hx ?_,he⟩
  rwa [components hp hj (hf.1 hx),mem_preimage,he]

lemma saturated {F : Set (E (k+1+j))} (hp : HalfSpace d) (hj : 1 ≤ j)
    (hf : Label (rotated d j r) F) : quotient (k+1) j ⁻¹' (quotient (k+1) j '' F) = F := by
  apply Subset.antisymm _ (subset_preimage_image _ _)
  rintro x ⟨y,hy,he⟩
  apply hf.2 y hy
  have hh := hf.1 hy
  rw [components hp hj hh,mem_preimage,← he]
  rw [surface hp] at hh
  exact mem_connectedComponentIn (show quotient (k+1) j y ∈ d.surface from hh)

lemma preimage_label (hp : HalfSpace d) (hj : 1 ≤ j) (hd : Label d D) (r : ℝ) :
    Label (rotated d j r) (quotient (k+1) j ⁻¹' D) := by
  have hh : quotient (k+1) j ⁻¹' D ⊆ (rotated d j r).surface := by
    rw [surface hp]
    exact preimage_mono hd.1
  refine ⟨hh,fun x hx => ?_⟩
  rw [components hp hj (hh hx)]
  exact preimage_mono (hd.2 _ hx)

end Corner.Rotation
