module
public import Resonant.SpinIndex.Index

@[expose] public noncomputable section
namespace Corner.SpinIndex
open Set Filter Topology MeasureTheory JetPull OrthogonalTube TubeChart
open scoped Classical ContDiff Real RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 470000
open ModeRank (amount grid)
variable {v : Normal} {M : Cylinder} {r i n : ℕ} {d : Data 3} {Γ : Set (E 3)}
  {h x φ ρ a b : ℝ} {U Y : Family 3} {Z : ℝ → ℝ → E 3} {s : E 2}
  {f : Revolution} {g : Placement} {T₀ : Fin r → Cylinder} {P₀ : Feet 3 r}
  {S : Fin r → Levels} {F : Fin r → Traveling}

variable {X : Fin r → Set (E 3)}

lemma component (he : d.surface = ⋃ i, X i) (hf : ∀ i, IsCompact (X i))
    (hc : ∀ i, IsConnected (X i)) (hp : Pairwise (fun i j => Disjoint (X i) (X j)))
    (hΓ : Label d Γ) (hC : IsConnected Γ) : ∃ i, Γ = X i := by
  obtain ⟨x,hx⟩ := hC.nonempty
  have hx' := hΓ.1 hx
  rw [he] at hx'
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx'
  have hs : X i ⊆ d.surface := he.symm ▸ subset_iUnion _ _
  refine ⟨i,Subset.antisymm ?_ (((hc i).isPreconnected.subset_connectedComponentIn hi hs).trans
    (hΓ.2 _ hx))⟩
  let J := {j : Fin r // j ≠ i}
  let T := ⋃ j : J, X j.val
  have ht : IsClosed T := isClosed_iUnion_of_finite fun _ => (hf _).isClosed
  have hu : Γ ⊆ X i ∪ T := by
    intro y hy
    have hz := hΓ.1 hy
    rw [he] at hz
    obtain ⟨j,hj⟩ := mem_iUnion.mp hz
    by_cases hh : j = i
    · exact .inl (hh ▸ hj)
    exact .inr (mem_iUnion.mpr ⟨⟨j,hh⟩,hj⟩)
  intro y hy
  by_contra hn
  obtain ⟨z,_,hz,hw⟩ := isPreconnected_closed_iff.mp hC.isPreconnected
    (X i) T (hf i).isClosed ht hu ⟨x,hx,hi⟩ ⟨y,hy,(hu hy).resolve_left hn⟩
  obtain ⟨j,hj⟩ := mem_iUnion.mp hw
  exact Set.disjoint_left.mp (hp j.property) hj hz

end Corner.SpinIndex
