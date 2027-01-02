module
public import Resonant.SmallRoot.Meridian
public import Resonant.TubeWeight.Extension
public import Resonant.TubeChart.Inputs
public import Resonant.Zoom.Components

@[expose] public noncomputable section
namespace Corner.SmallRoot
open Set Filter Topology MeasureTheory Meridian
open scoped Classical ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 460000
open CenterRank (single)
open BandRank (Slice box)
open BlockDegree (Ready Narrow Enough)
open Away (Regime)
open Centers (admissible)
variable {k n m j p : ℕ} {x y : E k} {a b c h t ε K J T S δ ρ C : ℝ}
  {v : Normal} {M : Cylinder} {A : Set ℝ} {L : Levels} {ψ : Traveling} {σ : Bool}
  {e : Fin k → Packet 1} {u w z : Packet 1} {l : ℤ} {f g : Wave} {α β : ℂ}
  {ι : Type} {R : Regime ι} {Z : ℕ → ℝ}

variable {N r : ℕ} {d : Data N} {D : Set (E N)}

lemma pieces (hd : Geometry d) (hD : Label d D) :
    ∃ r, ∃ X : Fin r → Set (E N), (∀ i, Label d (X i) ∧ IsConnected (X i)) ∧
      Pairwise (fun i j => Disjoint (X i) (X j)) ∧ D = ⋃ i, X i := by
  let A := connectedComponentIn d.surface '' D
  have ha (s) (hs : s ∈ A) : Label d s ∧ IsConnected s := by
    obtain ⟨x,hx,rfl⟩ := hs
    refine ⟨⟨connectedComponentIn_subset _ _,fun y hy => ?_⟩,
      isConnected_connectedComponentIn_iff.mpr (hD.1 hx)⟩
    rw [connectedComponentIn_eq hy]
  have hf : A.Finite := (Zoom.labels_finite hd).subset fun s hs => (ha s hs).1
  let _ := hf.fintype
  let F := (Fintype.equivFin A).symm
  refine ⟨_,fun i => (F i).val,fun i => ha _ (F i).property,?_,?_⟩
  · intro i j hij
    apply Set.disjoint_left.mpr
    intro x hi hj
    apply hij
    apply F.injective
    apply Subtype.ext
    obtain ⟨z,hz,he⟩ := (F i).property
    obtain ⟨w,hw,hg⟩ := (F j).property
    change x ∈ (F i).val at hi
    change x ∈ (F j).val at hj
    rw [← he] at hi ⊢
    rw [← hg] at hj ⊢
    exact (connectedComponentIn_eq hi).trans (connectedComponentIn_eq hj).symm
  ext x
  rw [mem_iUnion]
  constructor
  · intro hx
    obtain ⟨i,hi⟩ := F.surjective ⟨_,x,hx,rfl⟩
    exact ⟨i,hi.symm ▸ mem_connectedComponentIn (hD.1 hx)⟩
  rintro ⟨i,hi⟩
  obtain ⟨z,hz,he⟩ := (F i).property
  apply hD.2 z hz
  rwa [he]

variable {d₂ : Data 2} {D₂ : Set (E 2)} {U : Family 2} {M₀ : Fin r → Cylinder}

lemma assembled (hv : Calibrated v) (hd : Geometry d₂) (hD : Label d₂ D₂)
    (hu : Reference v d₂ D₂ U) (hp : Pieces d₂ D₂ (fun i x _ => (M₀ i).γ x))
    (hm : ∀ i, PlaneModel v d₂ (Set.range (M₀ i).γ) (M₀ i)) :
    BandRank.Approx d₂ U := by
  obtain ⟨b,hb⟩ := TubeWeight.curve hd hD hp hm
  have ha := TubeChart.plane_assembly hv hd hD hu hp hm hb
  have h (i) : Label d₂ (Set.range (M₀ i).γ) := by
    have he : Set.range (Function.uncurry (fun x (_ : ℝ) => (M₀ i).γ x)) = Set.range (M₀ i).γ := by
      ext z
      exact ⟨fun ⟨p,h⟩ => ⟨p.1,h⟩,fun ⟨x,h⟩ => ⟨(x,0),h⟩⟩
    exact he ▸ (hp.1 i).1
  choose L ψ hw hs hg using fun i => curve hv hd (h i) (hm i)
  exact BlockDegree.solutions (L₀ := L) (ψ₀ := ψ) ⟨hv,fun i => (hm i).1,hw,hs⟩ hg ha

theorem plane (hv : Calibrated v) (hd : Geometry d₂) (hD : Label d₂ D₂)
    (hu : Reference v d₂ D₂ U) : BandRank.Approx d₂ U := by
  obtain ⟨r,X,hX,hp,ht⟩ := pieces hd hD
  choose M hm using fun i => Curve.model hv hd (hX i).1 (hX i).2
  have he (i) : Set.range (M i).γ = X i := (hm i).2.2.2.1
  apply assembled (M₀ := M) hv hd hD hu
  · have hs (i) : Set.range (Function.uncurry (fun x (_ : ℝ) => (M i).γ x)) = X i := by
      rw [← he i]
      ext z
      exact ⟨fun ⟨p,h⟩ => ⟨p.1,h⟩,fun ⟨x,h⟩ => ⟨(x,0),h⟩⟩
    simpa only [Pieces,hs] using And.intro hX (And.intro hp ht)
  intro i
  rw [he i]
  exact hm i

end Corner.SmallRoot
