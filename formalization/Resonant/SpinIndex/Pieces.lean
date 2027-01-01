module
public import Resonant.SpinIndex.Components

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

def Ready (v : Normal) (f : Revolution) (ρ : ℝ) :=
  ρ ∈ f.I ∧ ∃ M L ψ, TorusModel v f ρ M ∧ Waves v M L ψ ∧
    MeanWindow.Separate v M ∧ BlockDegree.Enough v M

def Piece (v : Normal) (d : Data 3) (Γ : Set (E 3)) :=
  ∃ f ρ g, TorusFamily f ∧ Ready v f ρ ∧ Realizes f ρ g d.q (Lap d.p) ∧ Γ = torus f ρ g

lemma Piece.data (H : Piece v d Γ) :
    ∃ f ρ g M L ψ, TubeChart.image (Placed M g) = Γ ∧
      (TorusFamily f ∧ ρ ∈ f.I ∧ TorusModel v f ρ M ∧ Realizes f ρ g d.q (Lap d.p)) ∧
      Waves v M L ψ ∧ MeanWindow.Separate v M ∧ BlockDegree.Enough v M := by
  obtain ⟨f,ρ,g,hf,⟨hr,M,L,ψ,hm,hw,hs,hE⟩,hg,rfl⟩ := H
  exact ⟨f,ρ,g,M,L,ψ,(revolve hf hr hm).image_eq g,⟨hf,hr,hm,hg⟩,hw,hs,hE⟩

lemma Piece.topology (hd : Geometry d) (H : Piece v d Γ) (hs : Γ ⊆ d.surface) :
    IsCompact Γ ∧ IsConnected Γ := by
  obtain ⟨f,ρ,g,M,L,ψ,rfl,⟨hf,hr,hm,hg⟩,_⟩ := H.data
  have hl := toroidal hd hs hf hr hm hg
  exact ⟨compact hl, connected hl⟩

lemma selection (hv : Calibrated v) (hd : Geometry d) (hΓ : Label d Γ) (hr : Reference v d Γ U)
    (H : ∀ X, Label d X → IsConnected X → Piece v d X) :
    ∃ u, Select v d Γ U u := by
  obtain ⟨r,X,hX,hp,ht⟩ := SmallRoot.pieces hd hΓ
  choose f ρ g M L ψ he hm hw hs hE using fun i => (H _ (hX i).1 (hX i).2).data
  have hP : Pieces d Γ (fun i => Placed (M i) (g i)) := by
    change (∀ i, Label d (TubeChart.image (Placed (M i) (g i))) ∧
      IsConnected (TubeChart.image (Placed (M i) (g i)))) ∧
      Pairwise (fun i j => Disjoint (TubeChart.image (Placed (M i) (g i)))
        (TubeChart.image (Placed (M j) (g j)))) ∧ Γ = ⋃ i, TubeChart.image (Placed (M i) (g i))
    simp only [he]
    exact ⟨hX,hp,ht⟩
  obtain ⟨b,hb⟩ := TubeWeight.torus (𝓜 := M) (g₀ := g) (F₀ := f) (ρ₀ := ρ) hd hΓ hP hm
  have ha := toroidal_assembly (F := f) (ρ := ρ) (g := g) hv hd hΓ hr hP hm hb
  have hg : BandRank.Models v M L ψ := ⟨hv,fun i => (hm i).2.2.1.1,hw,hs⟩
  obtain ⟨Y,hy⟩ := FlatChoice.diagonal hd (BlockDegree.solutions hg hE ha)
  exact ⟨Y,hy.select hv hd hΓ hr (fun _ => weyl ha (fun i => (hm i).2.2.1.2.1) hg hy)⟩

end Corner.SpinIndex
