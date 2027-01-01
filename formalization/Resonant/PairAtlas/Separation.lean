module
public import Resonant.PairAtlas.Bundle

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

lemma inj (h : Bundle z d γ₀ γ₁ γ₂) :
    InjOn (point (coords z γ₀ γ₁ γ₂)) (box 4 true z.t z.B z.C (d/2)) := by
  rintro ⟨i,θ,v⟩ hi ⟨j,φ,w⟩ hj he
  have h₁ := classify h (i := i) hi.1 θ (v := v) hi.2.2
  have h₂ := classify h (i := j) hj.1 φ (v := w) hj.2.2
  have eq : i = j := h₁.symm.trans ((congrArg (label z.D d) he).trans h₂)
  subst j
  have hd : d < z.axis := by linarith [h.gaps.width,h.gaps.axis]
  have hm : d < z.mixed := by linarith [h.gaps.width,h.gaps.mixed]
  fin_cases i
  · have H := h.first hi.1
    unfold AxisBlock.Solved at H
    have hv := (Solution_bound H.solution hi.2.2 θ).trans hd
    have hw := (Solution_bound H.solution hj.2.2 φ).trans hd
    obtain ⟨rfl,hv'⟩ := AxisPlanes.inject (D := z.D) hi.2.1 hj.2.1 hv hw he
    have hh := add_left_cancel hv'
    change v = w at hh
    subst w
    rfl
  · have H := h.second hi.1
    unfold AxisBlock.Solved at H
    have hv := (Solution_bound H.solution hi.2.2 θ).trans hd
    have hw := (Solution_bound H.solution hj.2.2 φ).trans hd
    obtain ⟨rfl,hv'⟩ := AxisPlanes.inject (D := AxisPlanes.flip z.D) hi.2.1 hj.2.1 hv hw he
    have hh := add_left_cancel hv'
    change v = w at hh
    subst w
    rfl
  · have H := h.mixed hi.1
    unfold TwinBlock.Solved at H
    have hv := (Solution_bound H.solution hi.2.2 θ).trans hm
    have hw := (Solution_bound H.solution hj.2.2 φ).trans hm
    obtain ⟨rfl,hv'⟩ := TwinPlanes.inject (D := z.D) hi.2.1 hj.2.1 hv hw he
    have hh := add_left_cancel hv'
    change v = w at hh
    subst w
    rfl

end Corner.PairAtlas
