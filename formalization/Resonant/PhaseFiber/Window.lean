module
public import Resonant.PhaseFiber.Control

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
variable {H₀ : Control D G L R a}

structure Window (D : Family k m n) (F : E k → E k) (L : E n →L[ℝ] E n)
    (a d r : ℝ) : Prop where
  inside : ∀ θ v, ‖v‖ ≤ d → ‖D.point θ v‖ < r
  stable : ∀ θ, NearZero.Stable (D.field F θ) L d a
  regular : ∀ θ v, ‖v‖ ≤ d → ContDiffAt ℝ ∞ (Function.uncurry (D.field F)) (θ,v)

lemma Window.solve (h : Window D F L a d r) : ∃ γ, Solution (D.field F) γ d :=
  NormalGraph.solve h.regular (D.period_field _) h.stable

theorem Control.window (h : Control D G L R a) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ {F : E k → E k} {r : ℝ},
      R+1 < r → DilateField.Comparison F G r ε → Window D F L a d r := by
  have ha := h.pos
  have hR := h.radius
  filter_upwards [self_mem_nhdsWithin,h.uniform] with d hd hu
  change 0 < d at hd
  have h₁ := Azimuth.small.mul_const (1+(R+1)^2)
  have h₂ := Azimuth.small.add ((Azimuth.small.mul_const (1+R^2)).mul_const R)
  simp only [zero_mul,zero_add] at h₁ h₂
  filter_upwards [h₁.eventually (Iic_mem_nhds (half_pos ha)),
    h₂.eventually (gt_mem_nhds (show 0 < a*d/8 by positivity))] with ε he hg F r hr hf
  have hl (θ : E m) (v : E n) (hv : ‖v‖ ≤ d) : ‖D.point θ v‖ ≤ R+1 :=
    (D.bound _ _).trans (add_le_add (h.length θ) (hv.trans hu.1.le))
  have hs (θ : E m) (v : E n) (hv : ‖v‖ ≤ d) :=
    D.regular (hf.smooth _ ((hl θ v hv).trans hr.le))
  refine ⟨fun θ v hv => (hl θ v hv).trans_lt hr,fun θ => ?_,hs⟩
  refine ⟨ha,hd,h.lower,fun v hv => ?_,?_,fun v hv => ?_⟩
  · exact (hs θ v hv).comp v (contDiffAt_const.prodMk contDiffAt_id)
  · have hc := h.length θ
    have hb := hf.value (x := D.center θ) (by linarith)
    rw [h.zero,sub_zero] at hb
    rw [Family.field,D.origin]
    have := hf.nonneg
    exact ((D.shrink _ _).trans (hb.trans (by gcongr :
      ε + ε*(1+‖D.center θ‖^2)*‖D.center θ‖ ≤ ε + ε*(1+R^2)*R))).trans_lt hg
  · have hx := hl θ v hv
    have := hf.nonneg
    exact h.derivative_bound (hx.trans hr.le) (hu.2 θ v hv) (le_trans (by gcongr) he) hf

end Corner.PhaseFiber
