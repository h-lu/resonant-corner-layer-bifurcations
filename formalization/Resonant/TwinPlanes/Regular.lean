module
public import Resonant.TwinPlanes.Family

@[expose] public noncomputable section
namespace Corner.TwinPlanes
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

def group (L : E 2 →L[ℝ] E 1) : E 2 × E 2 →L[ℝ] E 1 × E 1 :=
  (L.comp (ContinuousLinearMap.fst ℝ _ _)).prod (L.comp (ContinuousLinearMap.snd ℝ _ _))

set_option synthInstance.maxHeartbeats 65000 in
lemma jacobian (D : PairAxes.Two) (α : E 2) (hv : ‖σ‖ < R) :
    Function.Bijective (fderiv ℝ (Function.uncurry (family D R).point) (α,σ)) := by
  let f := Function.uncurry (CircleNormal.circle R).point
  have hd : Differentiable ℝ f := (CircleNormal.circle R).smooth.differentiable (by simp)
  have hf (L : E 2 →L[ℝ] E 1) := (hd (group L (α,σ))).hasFDerivAt.comp (α,σ)
    (group L).hasFDerivAt
  have he : Function.uncurry (family D R).point =
      fun p => D.join ((f ∘ group grid.fst) p) ((f ∘ group grid.snd) p) :=
    funext fun p => point D R p.1 p.2
  rw [he]
  apply AxisPlanes.bij (by simp [E,Module.finrank_prod])
  rintro ⟨x,y⟩ h
  rw [AxisPlanes.derivative_join _ (hf grid.fst).differentiableAt
    (hf grid.snd).differentiableAt,(hf _).fderiv,(hf _).fderiv,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply] at h
  have h₁ := congrArg D.fst h
  have h₂ := congrArg D.snd h
  rw [D.left,map_zero] at h₁
  rw [D.right,map_zero] at h₂
  have hi := (CircleNormal.bij (grid.fst α) ((grid.bound₁ _).trans_lt hv)).1
  have hj := (CircleNormal.bij (grid.snd α) ((grid.bound₂ _).trans_lt hv)).1
  have hh : (grid.fst x,grid.fst y) = 0 := hi (h₁.trans (map_zero _).symm)
  have hg : (grid.snd x,grid.snd y) = 0 := hj (h₂.trans (map_zero _).symm)
  rw [Prod.mk_eq_zero] at hh hg ⊢
  exact ⟨grid.ext (hh.1.trans (map_zero _).symm) (hg.1.trans (map_zero _).symm),
    grid.ext (hh.2.trans (map_zero _).symm) (hg.2.trans (map_zero _).symm)⟩

end Corner.TwinPlanes
