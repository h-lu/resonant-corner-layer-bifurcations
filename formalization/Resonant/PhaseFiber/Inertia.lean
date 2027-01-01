module
public import Resonant.PhaseFiber.Graph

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
variable {z : E k}

namespace Graph
variable (h : Graph D γ Φ W F G L a d r ε j)
include h

lemma normal_index (θ : E m) :
    FiniteInertia (fderiv ℝ (gradient (fun v => Φ (D.chart γ θ v))) 0) j 0 := by
  obtain ⟨c,hc,he⟩ := h.data.factor
  have hb : ‖γ θ‖ ≤ d := by linarith [h.solution.norm θ,h.pos]
  have ha := h.window.stable θ
  have hg : gradient (fun v => Φ (D.chart γ θ v)) =ᶠ[𝓝 0]
      fun v => c • D.field F θ (γ θ + v) :=
    (continuousAt_id.norm.eventually (gt_mem_nhds h.zero)).mono fun v hv => h.grad θ hv he
  have hd := (ha.smooth _ hb).differentiableAt (by simp)
  have ht := (hasFDerivAt_id (𝕜 := ℝ) (0:E n)).const_add (γ θ)
  have hd' : HasFDerivAt (D.field F θ) (fderiv ℝ (D.field F θ) (γ θ)) (γ θ + id (0:E n)) := by
    simpa only [id_eq,add_zero] using hd.hasFDerivAt
  have de := (hd'.comp 0 ht).const_smul c
  have eq : fderiv ℝ (gradient (fun v => Φ (D.chart γ θ v))) 0 =
      c • fderiv ℝ (D.field F θ) (γ θ) := hg.fderiv_eq.trans de.fderiv
  have hs : ContDiffAt ℝ ∞ (fun v => Φ (D.chart γ θ v)) 0 :=
    (h.data.potential.smooth _ (h.inside θ h.zero).le).comp 0
      ((D.chart_smooth h.solution.smooth).contDiffAt.comp 0 (contDiffAt_const.prodMk contDiffAt_id))
  have hj := PhaseIndex.hessian hs
  rw [eq] at hj ⊢
  exact PhaseIndex.scale (h.robust _ (NearZero.sym_factor hj hc) (ha.bound _ hb)) hc

lemma inertia (hc : gradient (energy Φ (Function.uncurry (D.chart γ))) θ = 0) :
    ∃ q l, FiniteInertia (fderiv ℝ (gradient (energy Φ (Function.uncurry (D.chart γ)))) θ) q l ∧
      FiniteInertia (fderiv ℝ W (D.chart γ θ 0)) (j+q) l := by
  have hx := h.inside θ h.zero
  have he : W =ᶠ[𝓝 (D.chart γ θ 0)] gradient Φ :=
    (continuousAt_id.norm.eventually (gt_mem_nhds hx)).mono fun _ hy =>
      (h.data.potential.grad _ hy.le).symm
  exact h.section_data.inertia hc (h.normal_index θ) he.fderiv_eq

lemma capture (hz : W z = 0) (hv : ‖v‖ ≤ d) (he : D.point θ v = z) :
    D.chart γ θ 0 = z := by
  have hy : D.field F θ v = 0 := by
    rw [Family.field,he,(NearZero.eq_zero h.data _).mp hz,map_zero]
  rw [Family.graph,← h.solution.unique θ v hv hy,he]

end Graph

end Corner.PhaseFiber
