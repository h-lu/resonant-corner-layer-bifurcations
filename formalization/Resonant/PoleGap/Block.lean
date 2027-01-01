module
public import Resonant.PoleGap.Gap
public import Resonant.SlowWindow.Result

@[expose] public noncomputable section
namespace Corner.PoleGap
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Crossing Centers
open InverseSquare (Roots Expanding inverse)
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {f g : Line} {a b x y z h c r s t C A B ε δ ρ η : ℝ} {n m j i : ℕ}
  {K : Set ℝ} {U : ℝ → Levels} {σ τ : Bool} {l k d q : ℕ}
  {H : InverseSquare.Family} {S : Meridian.Scale}

open ShapeStrip (Block)
variable {P : Revolution} {G : Block v P}

lemma setting (hr : ρ ∈ interior G.K) (hs : SeparateDegrees v (G.Y ρ)) :
    ∃ S, ModeGap.Setting v S (G.Y ρ) (G.levels ρ) (ShapeFrame.waves G ρ) := by
  obtain ⟨S,hS⟩ := SlowWindow.estimates hr
  exact ⟨S,hS,(G.torus (interior_subset hr)).2.1,ShapeExpansion.waves hr,hs⟩

lemma protected_ae (hi : ShapeInterval P.I K) (hk : K ⊆ interior G.K) :
    ∀ᵐ ρ ∂volume, ρ ∈ K → SeparateDegrees v (G.Y ρ) →
      Protected v (G.Y ρ) (G.levels ρ) := by
  obtain ⟨hi',a,b,hab,rfl⟩ := hi
  have hp : Icc a b ⊆ Ioi 0 := by
    intro ρ hr
    have ht := G.torus (interior_subset (hk hr))
    rw [mem_Ioi,← ht.2.2.1]
    exact ht.1.1
  obtain ⟨H,j,C,hH⟩ := InverseSquare.roots G.cal.a_pos hp measurableSet_Icc
    (ShapeExpansion.centers ⟨hi',a,b,hab,rfl⟩ hk)
  filter_upwards [sparse H (Icc a b)] with ρ hx hr hs
  obtain ⟨S,D⟩ := setting (hk hr) hs
  have he := (G.torus (interior_subset (hk hr))).2.2.1
  exact protect hH (M := G.Y ρ) (S := S) (ψ := ShapeFrame.waves G ρ)
    (by rw [he]; exact D) (hp (left_mem_Icc.mpr hab.le))
    (by rwa [he]) (by rw [he]; exact hx hr)

end Corner.PoleGap
