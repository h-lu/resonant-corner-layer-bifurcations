module
public import Resonant.Carrier.Result
public import Resonant.Band.Plane

@[expose] public noncomputable section
namespace Corner.Carrier
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Meridian
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {f g w : Wave} {a b x y h c r t C A B ε δ ρ η : ℝ} {n m j i : ℕ}
variable {S : Scale} {P : Strip.Bound S M h} {u : Wave} {l k : ℕ}
open Centers Quartic
variable {σ τ : Bool}
variable {p q : ℝ} {s : ℂ}
variable {e d ξ ζ : Wave} {α β γ μ : ℂ}
variable {R : ℝ} {z : ℝ}
open Asymptotics Trial FlatForm
variable {F G Y U V : Line} {a₀ a₁ a₂ a₃ : ℝ → ℂ}


variable {d₀ : Data 2} {D : Set (Corner.E 2)}
  {P₀ : Revolution} {K : Set ℝ} {Y₀ : ℝ → Cylinder}
  {L₀ : ℝ → Levels} {W : ℝ → Traveling}

theorem curve_pair (hv : Calibrated v) (hd : Geometry d₀) (hD : Label d₀ D)
    (hm : PlaneModel v d₀ D M) (hw : Waves v M L ψ) : OnePair v M L ψ :=
  one_pair hv hm.1 hw (Band.plane hv hd hD hm)

theorem curve_iff (hv : Calibrated v) (hd : Geometry d₀) (hD : Label d₀ D) :
    (∃ M L ψ, PlaneModel v d₀ D M ∧ Waves v M L ψ ∧ CentersLaw v M L ∧ OnePair v M L ψ) ↔
      ∃ M L ψ, PlaneModel v d₀ D M ∧ Waves v M L ψ := by
  constructor
  · rintro ⟨M,L,ψ,hm,hw,_⟩
    exact ⟨M,L,ψ,hm,hw⟩
  rintro ⟨M,L,ψ,hm,hw⟩
  exact ⟨M,L,ψ,hm,hw,Centers.law hv hm.1 hw,curve_pair hv hd hD hm hw⟩

theorem torus_pair (hv : Calibrated v) (hm : ModelSmooth (Y₀ ρ))
    (hi : InnerSum v P₀ K Y₀) (hr : ρ ∈ K) (hw : Waves v (Y₀ ρ) L ψ) :
    OnePair v (Y₀ ρ) L ψ := one_pair hv hm hw (Band.torus hm hi hr)

theorem block_pair (hv : Calibrated v) (hf : TorusFamily P₀)
    (hi : ShapeInterval P₀.I K) (hi' : InnerSum v P₀ K Y₀)
    (hm : ∀ x ∈ K, TorusModel v P₀ x (Y₀ x))
    (hb : ShapeBounds v K Y₀ L₀ W) (he : TorusExpansion v K Y₀ L₀ W) :
    ∀ x ∈ K, OnePair v (Y₀ x) (L₀ x) (W x) := by
  intro x hx
  have hd := (hm x hx).1
  exact torus_pair hv hd hi' hx
    (ShapeGraph.waves hb he hx (TorusJet.beta hv hf hi.1 hi' hx hd))

def Inputs (v : Normal) (P : Revolution) (K : Set ℝ) :=
  ∃ Y L W, InnerSum v P K Y ∧ (∀ x ∈ K, TorusModel v P x (Y x)) ∧
    ShapeBounds v K Y L W ∧ TorusExpansion v K Y L W ∧ ShapeGraph.HighTrace K L ∧
    (∀ x ∈ K, SeparateDegrees v (Y x) → LowMeridian v (Y x) (L x)) ∧
    ∀ᵐ x ∂volume, x ∈ K → SeparateDegrees v (Y x) → Interaction v (Y x) (L x) (W x)

theorem analysis (hv : Calibrated v) (hf : TorusFamily P₀)
    (h : ∀ K, ShapeInterval P₀.I K → Inputs v P₀ K) : TorusAnalysis v P₀ := by
  apply TorusJet.analysis hv hf
  intro K hk
  obtain ⟨Y,L,W,hi,hm,hb,he,hs,hl,hg⟩ := h K hk
  exact ⟨Y,L,W,hi,hm,hb,he,hs,block_pair hv hf hk hi hm hb he,hl,hg⟩


end Corner.Carrier
