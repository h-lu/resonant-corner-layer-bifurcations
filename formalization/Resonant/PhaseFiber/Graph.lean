module
public import Resonant.PhaseFiber.Shift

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

def Robust (L : E n →L[ℝ] E n) (a : ℝ) (j : ℕ) :=
  ∀ M : E n →L[ℝ] E n, PhaseIndex.Sym M → ‖M-L‖ ≤ a → FiniteInertia M j 0

structure Graph (D : Family k m n) (γ : E m → E n) (Φ : E k → ℝ) (W F G : E k → E k)
    (L : E n →L[ℝ] E n) (a d r ε : ℝ) (j : ℕ) : Prop where
  data : DilateField.Data Φ W F G r ε
  window : Window D F L a d r
  solution : Solution (D.field F) γ d
  regular : ∀ θ v, ‖v‖ < d → Function.Bijective (fderiv ℝ (Function.uncurry D.point) (θ,v))
  robust : Robust L a j

namespace Graph
variable (h : Graph D γ Φ W F G L a d r ε j)
include h

lemma pos : 0 < d := (h.window.stable 0).radius

lemma bij (θ : E m) (hv : ‖v‖ < d/2) :
    Function.Bijective (fderiv ℝ (Function.uncurry (D.chart γ)) (θ,v)) :=
  D.chart_bij h.solution.smooth (h.regular _ _ (Solution_bound h.solution hv θ))

lemma inside (θ : E m) (hv : ‖v‖ < d/2) : ‖D.chart γ θ v‖ < r :=
  h.window.inside _ _ (Solution_bound h.solution hv θ).le

lemma zero : ‖(0:E n)‖ < d/2 := by rw [norm_zero]; exact half_pos h.pos

lemma grad (θ : E m) (hv : ‖v‖ < d/2) (hc : W = c • F) :
    gradient (fun w => Φ (D.chart γ θ w)) v = c • D.field F θ (γ θ + v) := by
  have hx := h.inside θ hv
  have he := ((h.data.potential.smooth _ hx.le).differentiableAt (by simp)).hasFDerivAt.comp v
    (D.chart_deriv γ θ v)
  apply ext_inner_right ℝ
  intro y
  rw [inner_gradient_left,real_inner_smul_left,Family.field,D.dual]
  erw [he.fderiv,ContinuousLinearMap.comp_apply,← inner_gradient_left,h.data.potential.grad _ hx.le,
    hc,Pi.smul_apply,real_inner_smul_left]
  rfl

lemma normal (θ : E m) (hv : ‖v‖ < d/2) :
    gradient (fun w => Φ (D.chart γ θ w)) v = 0 ↔ v = 0 := by
  obtain ⟨c,hc,he⟩ := h.data.factor
  rw [h.grad θ hv he,smul_eq_zero_iff_right hc.ne']
  constructor
  · intro hz
    exact add_eq_left.mp (h.solution.unique θ _ (Solution_bound h.solution hv θ).le hz)
  · rintro rfl
    rw [add_zero]
    exact h.solution.vanishes _

lemma section_data : Sheet Φ W (Function.uncurry (D.chart γ)) :=
  ⟨fun _ => (D.chart_smooth h.solution.smooth).contDiffAt,fun θ => h.bij θ h.zero,
   fun θ => h.data.potential.smooth _ (h.inside θ h.zero).le,
   fun θ => h.data.potential.grad _ (h.inside θ h.zero).le,
   fun θ => (h.normal θ h.zero).mpr rfl⟩

end Graph

end Corner.PhaseFiber
