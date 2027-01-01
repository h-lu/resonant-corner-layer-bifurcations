module
public import Resonant.Rotation.Differential
public import Resonant.Shell.Annulus
public import Resonant.Physical.Domain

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

lemma openSet (hd : Geometry d) (j : ℕ) (r : ℝ) : IsOpen (rotated d j r).Ω :=
  hd.2.1.1.preimage (continuous k j)

lemma region (hp : HalfSpace d) (hD : D ⊆ d.closed) (j : ℕ) :
    (quotient (k+1) j) ⁻¹' D =
      (fun z : E (j+1) × E (k+1) => ray z.1 z.2) '' (Corner.sphere (j+1) ×ˢ D) := by
  ext x
  constructor
  · intro hx
    have ht := hp _ (hD hx)
    exact ⟨(_,quotient (k+1) j x),⟨dir_norm ht,hx⟩,recover ht⟩
  rintro ⟨⟨e,a⟩,⟨he,ha⟩,rfl⟩
  change quotient (k+1) j (ray e a) ∈ D
  rwa [section_eq (Shell.unit_iff.mp he) (hp _ (hD ha)).le]

lemma compact (hp : HalfSpace d) (hD : D ⊆ d.closed) (hc : IsCompact D) (j : ℕ) :
    IsCompact ((quotient (k+1) j) ⁻¹' D) := by
  rw [region hp hD]
  have hs : IsCompact (Corner.sphere (j+1)) := by
    simpa [Corner.sphere,Metric.sphere,dist_zero_right] using isCompact_sphere (0 : E (j+1)) 1
  exact (hs.prod hc).image (joint k j).continuous

lemma connected (hp : HalfSpace d) (hD : D ⊆ d.closed) (hc : IsConnected D) (hj : 1 ≤ j) :
    IsConnected ((quotient (k+1) j) ⁻¹' D) := by
  rw [region hp hD]
  exact ((Shell.unit_connected (N := j+1) (by omega)).prod hc).image _ (joint k j).continuous.continuousOn

lemma closed (hp : HalfSpace d) (j : ℕ) (r : ℝ) :
    (rotated d j r).closed = quotient (k+1) j ⁻¹' d.closed := by
  apply Subset.antisymm
  · exact closure_minimal (preimage_mono subset_closure) (isClosed_closure.preimage (continuous k j))
  intro x hx
  have ht := hp _ hx
  have hm : MapsTo (ray (k := k) (dir (k := k) (j := j) x)) d.Ω (rotated d j r).Ω := by
    intro a ha
    change quotient (k+1) j _ ∈ d.Ω
    rwa [section_eq (dir_norm ht) (hp _ (subset_closure ha)).le]
  have he := hm.closure (ray _).continuous hx
  rwa [recover ht] at he

lemma surface (hp : HalfSpace d) (j : ℕ) (r : ℝ) :
    (rotated d j r).surface = quotient (k+1) j ⁻¹' d.surface := by
  rw [Data.surface,closed hp]
  rfl

lemma boundary (hd : Geometry d) (hp : HalfSpace d) (j : ℕ) (r : ℝ) :
    frontier (rotated d j r).Ω = quotient (k+1) j ⁻¹' frontier d.Ω := by
  rw [(openSet hd j r).frontier_eq,hd.2.1.1.frontier_eq,← Data.closed,closed hp]
  rfl

end Corner.Rotation
