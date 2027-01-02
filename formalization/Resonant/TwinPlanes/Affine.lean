module
public import Resonant.RadialPair.Eigen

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

def inc (D : PairAxes.Two) (α : E 2) : E 2 →L[ℝ] E 4 :=
  AxisPlanes.join D ((normal (grid.fst α)).comp grid.fst) ((normal (grid.snd α)).comp grid.snd)

def proj (D : PairAxes.Two) (α : E 2) : E 4 →L[ℝ] E 2 :=
  AxisPlanes.join grid ((CircleNormal.proj (grid.fst α)).comp D.fst)
    ((CircleNormal.proj (grid.snd α)).comp D.snd)

lemma inc_apply (D : PairAxes.Two) (α v : E 2) :
    inc D α v = D.join (normal (grid.fst α) (grid.fst v)) (normal (grid.snd α) (grid.snd v)) := rfl

lemma proj_apply (D : PairAxes.Two) (α : E 2) (x : E 4) :
    proj D α x =
    grid.join (CircleNormal.proj (grid.fst α) (D.fst x))
      (CircleNormal.proj (grid.snd α) (D.snd x)) := rfl

lemma inc_smooth (D : PairAxes.Two) :
    ContDiff ℝ ∞ (fun p : E 2 × E 2 => inc D p.1 p.2) := by
  simp only [inc_apply]
  apply AxisPlanes.smooth_join
  · exact (CircleNormal.circle 0).si.comp
      (f := fun p : E 2 × E 2 => (grid.fst p.1,grid.fst p.2))
      ((grid.fst.contDiff.comp contDiff_fst).prodMk (grid.fst.contDiff.comp contDiff_snd))
  exact (CircleNormal.circle 0).si.comp
    (f := fun p : E 2 × E 2 => (grid.snd p.1,grid.snd p.2))
    ((grid.snd.contDiff.comp contDiff_fst).prodMk (grid.snd.contDiff.comp contDiff_snd))

lemma proj_smooth (D : PairAxes.Two) :
    ContDiff ℝ ∞ (fun p : E 2 × E 4 => proj D p.1 p.2) := by
  simp only [proj_apply]
  apply AxisPlanes.smooth_join
  · exact (CircleNormal.circle 0).sp.comp
      (f := fun p : E 2 × E 4 => (grid.fst p.1,D.fst p.2))
      ((grid.fst.contDiff.comp contDiff_fst).prodMk (D.fst.contDiff.comp contDiff_snd))
  exact (CircleNormal.circle 0).sp.comp
    (f := fun p : E 2 × E 4 => (grid.snd p.1,D.snd p.2))
    ((grid.snd.contDiff.comp contDiff_fst).prodMk (D.snd.contDiff.comp contDiff_snd))

end Corner.TwinPlanes
