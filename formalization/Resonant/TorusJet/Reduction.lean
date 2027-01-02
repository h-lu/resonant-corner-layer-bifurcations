module
public import Resonant.TorusJet.Odd

@[expose] public noncomputable section
namespace Corner.TorusJet
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {F G : ℝ → Line} {f g : Line} {a b x h c r s u t C B ε δ ρ η : ℝ} {n m j i : ℕ}
open NormalODE
variable {K : Set ℝ} {W : ShapeJets} {P : Revolution} {Y : ℝ → Cylinder} {w : Line}
  {z : ℝ} {p : ℝ × ℝ}
variable {y : Line}


variable {U : ℝ → Levels} {W' : ℝ → Traveling}

theorem block (hv : Calibrated v) (hf : TorusFamily P)
    (hi : ShapeInterval P.I K) (hi' : InnerSum v P K Y)
    (hm : ∀ x ∈ K, TorusModel v P x (Y x))
    (hb : ShapeBounds v K Y U W') (he : TorusExpansion v K Y U W') (hs : ShapeGraph.HighTrace K U)
    (ho : ∀ x ∈ K, OnePair v (Y x) (U x) (W' x))
    (hl : ∀ x ∈ K, SeparateDegrees v (Y x) → LowMeridian v (Y x) (U x))
    (hg : ∀ᵐ x ∂volume, x ∈ K → SeparateDegrees v (Y x) → Interaction v (Y x) (U x) (W' x)) :
    ∃ T, BlockAnalysis v P K T :=
  ShapeGraph.block hv hi hi' hm (fun x hx => beta hv hf hi.1 hi' hx (hm x hx).1)
    hb he hs ho hl hg

def Inputs (v : Normal) (P : Revolution) (K : Set ℝ) :=
  ∃ Y U W', InnerSum v P K Y ∧ (∀ x ∈ K, TorusModel v P x (Y x)) ∧
    ShapeBounds v K Y U W' ∧ TorusExpansion v K Y U W' ∧ ShapeGraph.HighTrace K U ∧
    (∀ x ∈ K, OnePair v (Y x) (U x) (W' x)) ∧
    (∀ x ∈ K, SeparateDegrees v (Y x) → LowMeridian v (Y x) (U x)) ∧
    ∀ᵐ x ∂volume, x ∈ K → SeparateDegrees v (Y x) → Interaction v (Y x) (U x) (W' x)

theorem analysis (hv : Calibrated v) (hf : TorusFamily P)
    (h : ∀ K, ShapeInterval P.I K → Inputs v P K) : TorusAnalysis v P := by
  apply (Shapes.analysis_iff hf).mpr
  intro K hk
  obtain ⟨Y,U,W',hi',hm,hb,he,hs,ho,hl,hg⟩ := h K hk
  exact block hv hf hk hi' hm hb he hs ho hl hg


end Corner.TorusJet
