module
public import Resonant.ShapeGraph.Waves

@[expose] public noncomputable section
namespace Corner.ShapeGraph
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Crossing
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {F G : ℝ → Line} {f g : Line} {a b x y h c r s t C A B ε δ ρ η : ℝ} {n m j i : ℕ}
open Centers
variable {K : Set ℝ} {H : Line} {U : ℝ → Levels} {Y : ℝ → Cylinder}
  {W : ℝ → Traveling} {P : Revolution} {σ τ : Bool} {l k d q : ℕ} {z u w : ℝ}
variable {J D : Set ℝ}


lemma graphs (hv : Calibrated v) (hi : ShapeInterval P.I K)
    (hm : ∀ x ∈ K, TorusModel v P x (Y x))
    (hz : ∀ x ∈ K, betaZero v (Y x) = 0) (hb : ShapeBounds v K Y U W) : Graphs v.a K U := by
  obtain ⟨_,a,b,hab,rfl⟩ := hi
  obtain ⟨r,C,ε,R⟩ := uniform hv.2.2.2.2.1 isCompact_Icc
    (fun x hx => (hm x hx).2.1) (fun x hx => (hm x hx).2.2.1) hz hb
  have h := hm a (left_mem_Icc.mpr hab.le)
  exact R.graphs (h.2.2.1 ▸ h.1.1) hab.le

lemma centers (hv : Calibrated v) (hi : ShapeInterval P.I K)
    (hm : ∀ x ∈ K, TorusModel v P x (Y x))
    (hz : ∀ x ∈ K, betaZero v (Y x) = 0) (hb : ShapeBounds v K Y U W)
    (hs : HighTrace K U) : ShapeCenters v K U := by
  have hg := graphs hv hi hm hz hb
  obtain ⟨_,a,b,hab,rfl⟩ := hi
  have h := hm a (left_mem_Icc.mpr hab.le)
  exact hg.centers (h.2.2.1 ▸ h.1.1) hv.2.2.2.2.1 hs

theorem block (hv : Calibrated v) (hi : ShapeInterval P.I K) (hi' : InnerSum v P K Y)
    (hm : ∀ x ∈ K, TorusModel v P x (Y x))
    (hz : ∀ x ∈ K, betaZero v (Y x) = 0)
    (hb : ShapeBounds v K Y U W) (he : TorusExpansion v K Y U W) (hs : HighTrace K U)
    (ho : ∀ x ∈ K, OnePair v (Y x) (U x) (W x))
    (hl : ∀ x ∈ K, SeparateDegrees v (Y x) → LowMeridian v (Y x) (U x))
    (hg : ∀ᵐ x ∂volume, x ∈ K → SeparateDegrees v (Y x) → Interaction v (Y x) (U x) (W x)) :
    ∃ T, BlockAnalysis v P K T :=
  InverseSquare.block hv hi hi' (fun x hx => ⟨hm x hx,waves hb he hx (hz x hx),ho x hx,hl x hx⟩)
    he hb (centers hv hi hm hz hb hs) hg


end Corner.ShapeGraph
