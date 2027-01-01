module
public import Resonant.InverseSquare.Count

@[expose] public noncomputable section
namespace Corner.InverseSquare
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Crossing
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {F : Bool → Line} {f g : Line} {a b x y h c r s t C A B ε δ ρ η : ℝ} {n m j i : ℕ}
open Centers Azimuth
variable {K : Set ℝ} {U : ℝ → Levels} {σ τ : Bool} {l k d q : ℕ}
variable {H : Family}


def Sparse (H : Family) (j d : ℕ) (x : ℝ) :=
  ∀ q, ∀ᶠ k in atTop, ∀ σ τ, ∀ n m i l : ℕ, n+m ≤ k → i+l ≤ k →
    j ≤ n+m → j ≤ i+l → d ≤ n → i < n →
    window q k < |inverse (H n m σ) x - inverse (H i l τ) x|

lemma avoid_windows (he : ∀ n m i l : ℕ, ∀ σ τ, j ≤ n+m → j ≤ i+l → d ≤ n → i < n →
    Expanding K (inverse (H n m σ) - inverse (H i l τ))) (q : ℕ) (σ τ : Bool) :
    ∀ᵐ x ∂volume, ∀ᶠ k in atTop, x ∉ ⋃ z, close K H j d q σ τ k z := by
  apply avoid (q := q)
  intro k
  apply union_bound
  intro z
  unfold close
  dsimp only
  split
  · rename_i h
    obtain ⟨hn,hi,hd,hl⟩ := h
    exact (he _ _ _ _ σ τ hn hi hd hl).volume_le (by unfold window; positivity)
  simp

lemma sparse (he : ∀ n m i l : ℕ, ∀ σ τ, j ≤ n+m → j ≤ i+l → d ≤ n → i < n →
    Expanding K (inverse (H n m σ) - inverse (H i l τ))) :
    ∀ᵐ x ∂volume, x ∈ K → Sparse H j d x := by
  have hu : ∀ᵐ x ∂volume, ∀ q σ τ, ∀ᶠ k in atTop,
      x ∉ ⋃ z, close K H j d q σ τ k z :=
    ae_all_iff.mpr fun q => ae_all_iff.mpr fun σ => ae_all_iff.mpr fun τ => avoid_windows he q σ τ
  filter_upwards [hu] with x hx hk q
  refine Filter.eventually_all.mpr fun σ => Filter.eventually_all.mpr fun τ => ?_
  filter_upwards [hx q σ τ] with k hh n m i l hn hi hn' hi' hd hl
  let z : Quad k := (⟨n,by omega⟩,⟨m,by omega⟩,⟨i,by omega⟩,⟨l,by omega⟩)
  by_contra! h
  apply hh
  refine mem_iUnion.mpr ⟨z,?_⟩
  simp only [close,z,hn',hi',hd,hl,and_self,ite_true]
  exact ⟨hk,h⟩

lemma Sparse.gap (hx : Sparse H j d x) (q : ℕ) :
    ∀ᶠ k in atTop, ∀ n m i l : ℕ, ∀ σ τ, n+m ≤ k → i+l ≤ k →
    j ≤ n+m → j ≤ i+l → d ≤ max n i → n ≠ i →
    window q k < |inverse (H n m σ) x - inverse (H i l τ) x| := by
  filter_upwards [hx q] with k hh n m i l σ τ hn hi hn' hi' hd hne
  rcases hne.lt_or_gt with h|h
  · rw [abs_sub_comm]
    exact hh τ σ i l n m hi hn hi' hn' (by omega) h
  exact hh σ τ n m i l hn hi hn' hi' (by omega) h


end Corner.InverseSquare
