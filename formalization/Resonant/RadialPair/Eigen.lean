module
public import Resonant.RadialPair.Rotate

@[expose] public noncomputable section
namespace Corner.RadialPair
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

lemma eigen (B C R : ℝ) (x y : E 2)
    (hl : line (grid.fst y) =
      (B*line (grid.fst x)+C*line (grid.snd x))*R^2)
    (hr : line (grid.snd y) =
      (B*line (grid.snd x)+C*line (grid.fst x))*R^2) :
    y = DiagonalPair.block diagonal ((B+C)*R^2) ((B-C)*R^2) x := by
  rw [DiagonalPair.apply]
  apply diagonal.ext <;> apply line.injective
  · rw [diagonal.left,diag_sum,hl,hr,map_smul,diag_sum,smul_eq_mul]
    ring
  rw [diagonal.right,diag_diff,hl,hr,map_smul,diag_diff,smul_eq_mul]
  ring

end Corner.RadialPair
