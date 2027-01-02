module
public import Resonant.Locality.Tail

@[expose] public noncomputable section
namespace Corner.Shared
open Set Filter Topology Metric MeasureTheory TopologicalSpace Physical Outside Zoom Locality Flatten
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 420000
variable {N : ℕ} {d e : Data N} {x y z : E N} {D S T : Set (E N)} {U V : Family N}
  {v : Normal} {A B : Coeff N} {i j k n : ℕ} {a b c h r s t : ℝ}
  {ι : Type} {l : Filter ι} {τ : ι → ℝ} {X : ι → E N}

/-- Common lower components. Labels on all other components can be chosen independently. -/
structure Pair (v : Normal) (d e : Data N) (D S T : Set (E N)) (U V : Family N) : Prop where
  left : Geometry d
  right : Geometry e
  label : Label d D
  label' : Label e D
  gap : JetEq D d.q e.q
  mean : JetEq D (Lap d.p) (Lap e.p)
  first : Label d S
  second : Label e T
  in_first : D ⊆ S
  in_second : D ⊆ T
  ref : Reference v d S U
  ref' : Reference v e T V

namespace Pair
variable (p : Pair v d e D S T U V)
include p

lemma atR (hy : y ∈ D) (r : ℝ) : d.atR y r = e.atR y r := by
  rw [Data.atR,Data.atR,(normals p.gap hy).2]

lemma leading (hy : y ∈ D) : W₀ v d S y = W₀ v e T y := by
  rw [W_value p.left p.first (p.label.1 hy),W_value p.right p.second (p.label'.1 hy),
    ite_eq_left (p.in_first hy),ite_eq_left (p.in_second hy),
    (normals p.gap hy).1]

lemma expansion (hA : Expansion v d S U A) (hB : Expansion v e T V B)
    (h : Until D A B k) (hy : y ∈ D) (hh : Tendsto τ l (𝓝[>] 0)) (hx : Tendsto X l (𝓝 x)) :
    Tendsto (fun i => difference d e U V k y (τ i) (X i)) l
      (𝓝 ((A k y - B k y) (height (d.normal y) x))) := by
  obtain ⟨Y,σ,hY,hs,he⟩ := ray p.left p.label hy hh hx
  have hf := coefficient hA k (p.label.1 hy) hY hs (he.mono fun _ hi => p.label.1 hi.1) hh
  have hg := coefficient hB k (p.label'.1 hy) hY hs (he.mono fun _ hi => p.label'.1 hi.1) hh
  apply (hf.sub hg).congr'
  filter_upwards [he] with i hi
  have h₁ : cutoff A k (τ i) (Y i) (σ i) = cutoff B k (τ i) (Y i) (σ i) :=
    Finset.sum_congr rfl fun j hj => by rw [h j (Finset.mem_range.mp hj) _ hi.1]
  rw [difference,hi.2,p.atR hi.1,h₁,← sub_div,sub_sub_sub_cancel_right]

end Pair

end Corner.Shared
