module
public import Resonant.WindowArea.Generic
public import Resonant.Reference.Result
public import Resonant.CircleAtlas.Result
public import Resonant.PairAtlas.Result
public import Resonant.TubeWeight.Single

@[expose] public noncomputable section
namespace Corner.WindowArea
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {v : Normal} {Y : Cylinder} {L : Levels} {ψ : Traveling}
    {N k n m j i M : ℕ} {a b c r s t C A B H p θ ε δ ρ η h x y D : ℝ}
    {d : Data N} {U : Family N} {f : Field N} {σ : Bool}
open Centers MeanWindow SingularPatch
open scoped ENNReal
open WindowGap
variable {ι X : Type} {I : Set ℝ} {V : ι → Set ℝ} {R : ℝ} {z : ℕ → ℕ → ℝ}
open WindowSum
variable {S : Scheme v Y L p} {T C₀ : ℝ} {gen : Bool} {K : Set ℝ}
open WindowRate
open scoped Real
variable {q : ℝ × ℝ → ℝ≥0∞} {w : ℝ≥0∞}
variable {d₃ : Data 3} {U₃ : Family 3} {f₃ : Field 3}
    {d₂ : Data 2} {U₂ : Family 2} {f₂ : Field 2}
variable {K₀ : Set (E N)} {g : Field N} {P : Revolution} {G : Placement}

lemma plane_lower (hv : Calibrated v) (hd : Geometry d₂) (hc : IsConnected d₂.surface) :
    LowerBound d₂ (curveConstant v d₂) := by
  obtain ⟨Y,L,ψ,hm,hw,hl,_,f,_,he⟩ := curveEndpoints v hv d₂ hd hc
  obtain ⟨U,hU⟩ := RefBuild.single_reference hv hd (TubeWeight.all_label d₂)
  rw [normalise hv hd hm]
  exact curve hv hd hU hm.1 hw hl hm.2.1 (he U hU)

theorem plane_counts (hv : Calibrated v) (hd : Geometry d₂) (hc : IsConnected d₂.surface) :
    SingularCounts d₂ (curveConstant v d₂) (curveConstant v d₂) := by
  refine collect hd (plane_lower hv hd hc) (fun g hg hd' _ => ?_)
  rw [← hg.constant hd v]
  exact plane_lower hv hd' (by rwa [hg.surface])

def occurs (v : Normal) (P : Revolution) (ρ : ℝ) :=
  ∀ (d : Data 3) (g : Placement), Geometry d → d.surface = Corner.torus P ρ g →
    Realizes P ρ g d.q (Lap d.p) → SingularCounts d (3*π*v.a/(16*ρ)) (5*π*v.a/(8*ρ))

lemma torus_counts (hv : Calibrated v) (hm : TorusModel v P ρ Y) (hw : Waves v Y L ψ)
    (hl : CentersLaw v Y L) (hs : SeparateDegrees v Y) (hi : Interaction v Y L ψ)
    (he : ∀ d : Data 3, ∀ g, Geometry d → d.surface = Corner.torus P ρ g →
      Realizes P ρ g d.q (Lap d.p) → ∃ b, ∀ U, Reference v d d.surface U → EndLaw v d U b Y L ψ) :
    occurs v P ρ := by
  have h (d : Data 3) (g : Placement) (hd : Geometry d) (hh : d.surface = Corner.torus P ρ g)
      (hr : Realizes P ρ g d.q (Lap d.p)) :
      LowerBound d (ordinary v ρ) ∧ (SimpleFolds d → LowerBound d (generic v ρ)) := by
    obtain ⟨b,hb⟩ := he d g hd hh hr
    obtain ⟨U,hU⟩ := RefBuild.single_reference hv hd (TubeWeight.all_label d)
    have hh' := torus hv hd hU hm.1 hw hl hm.2.1 hs hi (hb _ hU)
    rwa [hm.2.2.1] at hh'
  intro d g hd hh hr
  exact collect hd (h d g hd hh hr).1 fun w hw hd' =>
    (h _ g hd' (hw.surface.trans hh) (hw.jets hh hr)).2

theorem torus_full (hv : Calibrated v) (hf : TorusFamily P) :
    ∃ J : ShapeSelection, Exhaustion v P J ∧ ∀ ρ ∈ J.good, occurs v P ρ := by
  obtain ⟨J,hJ,h⟩ := torusEndpoints v hv P hf
  refine ⟨J,hJ,fun ρ hρ => ?_⟩
  obtain ⟨hm,hw,hl,hs,hi,he⟩ := h ρ hρ
  refine torus_counts hv hm hw hl hs hi ?_
  intro d g hd hh hr
  obtain ⟨b,_,hb⟩ := he d g hd hh hr
  exact ⟨b,hb⟩

end Corner.WindowArea
