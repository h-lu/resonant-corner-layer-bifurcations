module
public import Resonant.PhaseFiber.Window

@[expose] public noncomputable section
namespace Corner.PhaseFiber
open Set Filter Topology MeasureTheory Metric
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 450000
open MovingJet RadialJet BlockSpeed
variable {k n m j l : ℕ} {x y u w : E k} {Φ Ψ : E k → ℝ} {F G Q : E k → E k}
    {a b c d s t r A B C H ε δ η ρ p : ℝ} {J K : E k →L[ℝ] E k} {tor : Bool}
open NearZero
variable {θ α : E m} {v y₀ : E n} {Y : E m → E n → E n}
    {P : E m → E n → E k} {γ : E m → E n} {L : E n →L[ℝ] E n}
    {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
open NormalGraph
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {f : E m × E n → ℝ} {U : E m × E n → E k} {W : E k → E k}
variable {R : ℝ} {M : E n →L[ℝ] E n}
variable {D : Family k m n}
open PhaseSection

def shift (γ : E m → E n) (p : E m × E n) := (p.1,γ p.1 + p.2)

lemma shift_smooth (h : ContDiff ℝ ∞ γ) : ContDiff ℝ ∞ (shift γ) :=
  contDiff_fst.prodMk ((h.comp contDiff_fst).add contDiff_snd)

lemma shift_bij (h : ContDiff ℝ ∞ γ) (p : E m × E n) :
    Function.Bijective (fderiv ℝ (shift γ) p) := by
  apply invert (Y := fun t v => γ t + v) ((h.comp contDiff_fst).add contDiff_snd).contDiffAt
  have he := (hasFDerivAt_id (𝕜 := ℝ) p.2).const_add (γ p.1)
  erw [he.fderiv]
  exact Function.injective_id

def Family.chart (D : Family k m n) (γ : E m → E n) (θ : E m) (v : E n) :=
  D.point θ (γ θ + v)

lemma Family.graph (D : Family k m n) (γ : E m → E n) (θ : E m) :
    D.chart γ θ 0 = D.point θ (γ θ) := by simp [chart]

lemma Family.chart_period (D : Family k m n) (h : Solution Y γ d) (i : Fin m) :
    Function.Periodic (D.chart γ) (EuclideanSpace.single i period) := by
  intro θ
  funext v
  rw [chart,D.period_point i θ,h.periodic i θ,chart]

lemma Family.chart_smooth (D : Family k m n) (h : ContDiff ℝ ∞ γ) :
    ContDiff ℝ ∞ (Function.uncurry (D.chart γ)) :=
  D.smooth.comp (shift_smooth h)

lemma Family.chart_bij (D : Family k m n) (h : ContDiff ℝ ∞ γ)
    (hb : Function.Bijective (fderiv ℝ (Function.uncurry D.point) (θ,γ θ + v))) :
    Function.Bijective (fderiv ℝ (Function.uncurry (D.chart γ)) (θ,v)) := by
  change Function.Bijective (fderiv ℝ (Function.uncurry D.point ∘ shift γ) (θ,v))
  rw [fderiv_comp _ (D.smooth.differentiable (by simp) _) ((shift_smooth h).differentiable (by simp) _)]
  exact hb.comp (shift_bij h (θ,v))

lemma Family.chart_deriv (D : Family k m n) (γ : E m → E n) (θ : E m) (v : E n) :
    HasFDerivAt (D.chart γ θ) (D.inc θ) v := by
  have he := (D.derivative θ (γ θ + v)).comp v
    ((hasFDerivAt_id (𝕜 := ℝ) v).const_add (γ θ))
  exact he

lemma Solution_bound (h : Solution Y γ d) (hv : ‖v‖ < d/2) (θ : E m) :
    ‖γ θ + v‖ < d :=
  (norm_add_le _ _).trans_lt (by linarith [h.norm θ,norm_nonneg v])

end Corner.PhaseFiber
