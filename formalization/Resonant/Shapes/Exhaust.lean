module
public import Resonant.Shapes.Intervals
public import Corner.Endpoint

@[expose] public noncomputable section
namespace Corner.Shapes
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Crossing
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {F : Bool → Line} {f : Revolution} {I K : Set ℝ} {S : ShapeSelection} {T : ShapeBlock} {a b x y h c r s u t C A B ε δ ρ η : ℝ} {n m j i : ℕ}


lemma exhaust (hf : TorusFamily f)
    (ha : ∀ K, ShapeInterval f.I K → ∃ T, BlockAnalysis v f K T) :
    ∃ S, Exhaustion v f S := by
  obtain ⟨K,hK,hc⟩ := intervals hf.1 hf.2.1.nonempty
  choose T ht using fun i => ha (K i) (hK i)
  have hg : ∀ i, Full (K i) (T i).good := fun i => (ht i).2.2.2.2.2.1
  obtain ⟨p,hp⟩ := pick (T := T) hc
  exact ⟨⟨K,T,common f.I K T,p⟩,fun i => ⟨hK i,ht i⟩,hc,rfl,full _ hg,hp⟩

lemma analysis_iff (hf : TorusFamily f) :
    TorusAnalysis v f ↔ ∀ K, ShapeInterval f.I K → ∃ T, BlockAnalysis v f K T :=
  ⟨And.left,fun h => ⟨h,exhaust hf h⟩⟩

def AtShape (v : Normal) (f : Revolution) (ρ : ℝ) (T : ShapeBlock) :=
  let Y := T.M ρ
  let L := T.L ρ
  let ψ := T.ψ ρ
  TorusModel v f ρ Y ∧ Waves v Y L ψ ∧ CentersLaw v Y L ∧
    OnePair v Y L ψ ∧ SeparateDegrees v Y ∧ Interaction v Y L ψ ∧ LowMeridian v Y L

lemma at_shape (h : Exhaustion v f S) (hρ : ρ ∈ S.good) :
    ρ ∈ f.I ∧ AtShape v f ρ (S.atShape ρ) := by
  obtain ⟨ht,hg⟩ := h.2.2.2.2 ρ hρ
  have ha := (h.1 (S.pick ρ)).2
  obtain ⟨hm,hw,hc,hq,_⟩ := ha.2.1 ρ (interior_subset ht)
  exact ⟨h.2.2.2.1.1 hρ,hm,hw,hc,hq,ha.2.2.2.2.2.2 ρ hg⟩

theorem select (h : TorusAnalysis v f) :
    ∃ S, Exhaustion v f S ∧ Full f.I S.good ∧ ∀ ρ ∈ S.good, AtShape v f ρ (S.atShape ρ) := by
  obtain ⟨S,hs⟩ := h.2
  exact ⟨S,hs,hs.2.2.2.1,fun _ hρ => (at_shape hs hρ).2⟩


end Corner.Shapes
