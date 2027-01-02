module
public import Resonant.PairAtlas.Atlas
public import Resonant.PairEnd.Shapes

@[expose] public noncomputable section
namespace Corner.PairAtlas
open Set Filter Topology MeasureTheory Metric
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 450000
open MovingJet RadialJet BlockSpeed
variable {k n m j l : ℕ} {x y u w : E k} {Φ Ψ : E k → ℝ} {F G Q : E k → E k}
    {a b c d s t r A B C H ε δ η ρ p : ℝ} {J K : E k →L[ℝ] E k} {tor : Bool}
open PairAxes CircleFrame PhaseFiber
variable {D E₀ : PairAxes.Two} {U₀ : Axes k m n}
    {θ φ : E 1} {v w₀ : E 3} {ξ η : E 4} {u₁ u₂ : E 2} {R : ℝ}
    {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
variable {α β σ τ : E 2} {ξ₀ η₀ : E 1}
open RadialPair (grid)
open PairRegime PairGaps PhaseAtlas
variable {z : Item}
variable {γ₀ γ₁ : E 1 → E 3} {γ₂ : E 2 → E 2} {i : Fin 3}

theorem shapes {v₀ : Normal} {f₀ : Revolution} (hv : Calibrated v₀)
    (hf : TorusFamily f₀) (ha : TorusAnalysis v₀ f₀) : ShapeEnds v₀ f₀ :=
  PairEnd.shapes criterion hv hf ha

end Corner.PairAtlas
