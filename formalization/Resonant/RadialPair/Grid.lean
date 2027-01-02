module
public import Resonant.AxisBlock.Normal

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
    {Z : Type}
variable {α β σ τ : E 2} {ξ₀ η₀ : E 1}

def grid : PairAxes.PairLines := standard 1 1

lemma first (α : E 2) : line (grid.fst α) = α 0 := rfl
lemma second (α : E 2) : line (grid.snd α) = α 1 := rfl

lemma domain (α : E 2) : Fundamental α ↔ Fundamental (grid.fst α) ∧ Fundamental (grid.snd α) := by
  rw [CircleFrame.domain,CircleFrame.domain,first,second]
  exact ⟨fun h => ⟨h 0,h 1⟩,fun h i => by fin_cases i; exact h.1; exact h.2⟩

lemma step (i : Fin 2) :
    grid.fst (EuclideanSpace.single i period) = (if i = 0 then CircleFrame.shift else 0) ∧
    grid.snd (EuclideanSpace.single i period) = (if i = 1 then CircleFrame.shift else 0) := by
  constructor <;> apply line.injective
  · rw [first]
    fin_cases i <;> simp [CircleFrame.shift]
  rw [second]
  fin_cases i <;> simp [CircleFrame.shift]

lemma periodic₁ {f : E 1 → Z} (h : Function.Periodic f CircleFrame.shift) (i : Fin 2) (α : E 2) :
    f (grid.fst (α + EuclideanSpace.single i period)) = f (grid.fst α) := by
  rw [map_add,(step i).1]
  split
  · exact h _
  rw [add_zero]

lemma periodic₂ {f : E 1 → Z} (h : Function.Periodic f CircleFrame.shift) (i : Fin 2) (α : E 2) :
    f (grid.snd (α + EuclideanSpace.single i period)) = f (grid.snd α) := by
  rw [map_add,(step i).2]
  split
  · exact h _
  rw [add_zero]

end Corner.RadialPair
