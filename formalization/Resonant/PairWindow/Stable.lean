module
public import Resonant.PairWindow.Area

@[expose] public noncomputable section
namespace Corner.PairWindow
open Set Filter Topology MeasureTheory Metric
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 450000
open MovingJet RadialJet BlockSpeed
variable {k n m j l : ℕ} {x y u w : E k} {Φ Ψ : E k → ℝ} {F G Q : E k → E k}
    {a b c d s t r A B C H ε δ η ρ p : ℝ} {J K : E k →L[ℝ] E k} {tor : Bool}
open Away Isolate
variable {ι κ : Type} {R : Regime ι} {S : Regime κ} {f g q : ι → ℝ}
  {v₀ : ι → E k} {b₀ : Bool} {i₀ : κ → ι}
open SlowScale PairRegime
variable {u : ι → Item} {z : Item}
variable {ξ η : E 4} {X Y : ι → E 4} {v : Item}
open PhaseFiber PairDerivative
variable {D : PhaseFiber.Family 4 m n} {L : E n →L[ℝ] E n} {γ : E m → E n}

namespace Area
variable (h : Area z d)
include h

lemma pos : 0 < size z := by
  unfold size
  linarith [h.valid.axis_pos,h.valid.mixed_pos]

lemma window (hc : PhaseFiber.Control D z.model L (size z) (Real.sqrt d)) :
    Window D z.F L (Real.sqrt d) d z.r := by
  have H := h.valid.data
  have hb (θ : E m) (v : E n) (hv : ‖v‖ ≤ d) : ‖D.point θ v‖ ≤ size z+1 :=
    (D.bound _ _).trans (add_le_add (hc.length _) (hv.trans h.small))
  have hs (θ : E m) (v : E n) (hv : ‖v‖ ≤ d) :=
    D.regular (H.smooth _ ((hb θ v hv).trans h.outer.le))
  have he := H.nonneg
  have hw := h.pos
  refine ⟨fun θ v hv => (hb θ v hv).trans_lt h.outer,fun θ => ?_,hs⟩
  refine ⟨hc.pos,h.width,hc.lower,fun v hv => ?_,?_,fun v hv => ?_⟩
  · exact (hs θ v hv).comp v (contDiffAt_const.prodMk contDiffAt_id)
  · have hy := (hc.length θ).trans (le_add_of_nonneg_right zero_le_one)
    have ht := H.value (hy.trans h.outer.le)
    rw [hc.zero,sub_zero] at ht
    rw [PhaseFiber.Family.field,D.origin]
    exact ((D.shrink _ _).trans ht).trans_lt ((show
      z.ε+z.ε*(1+‖D.center θ‖^2)*‖D.center θ‖ ≤ z.ε+z.ε*(1+(size z+1)^2)*(size z+1)
      by gcongr).trans_lt h.residual)
  · have hx := hb θ v hv
    refine hc.derivative_bound (hx.trans h.outer.le) ?_ ((show
      z.ε*(1+‖D.point θ v‖^2) ≤ z.ε*(1+(size z+1)^2) by gcongr).trans h.perturb) H.toComparison
    refine (estimate z hx ((hc.length θ).trans (le_add_of_nonneg_right zero_le_one))).trans ?_
    rw [← dist_eq_norm,D.dist]
    exact (mul_le_mul_of_nonneg_left hv
      (mul_nonneg (PairDerivative.nonneg _) (by positivity))).trans h.drift

theorem graph (hc : PhaseFiber.Control D z.model L (size z) (Real.sqrt d))
    (hb : ∀ θ v, ‖v‖ < d → Function.Bijective (fderiv ℝ (Function.uncurry D.point) (θ,v)))
    (hr : Robust L (Real.sqrt d) j) :
    ∃ γ, Graph D γ z.Φ z.W z.F z.model L (Real.sqrt d) d z.r z.ε j := by
  obtain ⟨γ,hγ⟩ := (h.window hc).solve
  exact ⟨γ,h.valid.data,h.window hc,hγ,hb,hr⟩

end Area

end Corner.PairWindow
