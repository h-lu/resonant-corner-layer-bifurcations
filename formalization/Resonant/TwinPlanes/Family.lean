module
public import Resonant.TwinPlanes.Affine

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

def family (D : PairAxes.Two) (R : ℝ) : PhaseFiber.Family 4 2 2 where
  center α := D.join (R • dir (grid.fst α)) (R • dir (grid.snd α))
  inc := inc D
  proj := proj D
  iso α v := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [inc_apply,D.norm_join,isometry,isometry,grid.norm_sq v]
  dual α x v := by
    rw [inc_apply,proj_apply,grid.inner_join,AxisPlanes.inner_join,CircleNormal.pair,CircleNormal.pair]
  sc := AxisPlanes.smooth_join D
    ((contDiff_const (c := R)).smul (CircleFrame.smooth.comp grid.fst.contDiff))
    ((contDiff_const (c := R)).smul (CircleFrame.smooth.comp grid.snd.contDiff))
  si := inc_smooth D
  sp := proj_smooth D
  pc i α := by simp only [RadialPair.periodic₁ periodic i α,RadialPair.periodic₂ periodic i α]
  pi i α := by
    simp only [inc,normal,RadialPair.periodic₁ periodic i α,RadialPair.periodic₂ periodic i α]
  pp i α := by
    simp only [proj,CircleNormal.proj,RadialPair.periodic₁ periodic i α,
      RadialPair.periodic₂ periodic i α]

lemma point (D : PairAxes.Two) (R : ℝ) (α v : E 2) :
    (family D R).point α v =
      D.join ((CircleNormal.circle R).point (grid.fst α) (grid.fst v))
        ((CircleNormal.circle R).point (grid.snd α) (grid.snd v)) := by
  change D.join (R • dir (grid.fst α)) (R • dir (grid.snd α)) + inc D α v = _
  rw [inc_apply,AxisPlanes.add]
  rfl

lemma inject (ht : Fundamental α) (hp : Fundamental β) (hv : ‖σ‖ < R) (hw : ‖τ‖ < R)
    (he : (family D R).point α σ = (family D R).point β τ) :
    α = β ∧ σ = τ := by
  rw [point,point] at he
  obtain ⟨h₁,h₂⟩ := AxisPlanes.ip _ _ _ _ _ he
  rw [RadialPair.domain] at ht hp
  obtain ⟨ha,hv'⟩ := CircleNormal.unique ht.1 hp.1 ((grid.bound₁ _).trans_lt hv)
    ((grid.bound₁ _).trans_lt hw) h₁
  obtain ⟨hb,hw'⟩ := CircleNormal.unique ht.2 hp.2 ((grid.bound₂ _).trans_lt hv)
    ((grid.bound₂ _).trans_lt hw) h₂
  exact ⟨grid.ext ha hb,grid.ext hv' hw'⟩

end Corner.TwinPlanes
