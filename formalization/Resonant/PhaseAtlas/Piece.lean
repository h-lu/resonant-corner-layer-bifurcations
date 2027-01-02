module
public import Resonant.PhaseFiber.Inertia

@[expose] public noncomputable section
namespace Corner.PhaseAtlas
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
variable {D : PhaseFiber.Family k m n}
open PhaseSection
variable {z : E k}
open PhaseFiber CircleFrame
variable {A₀ : PhaseCoords k} {i : Fin 3} {q : Angles}

structure Piece (Φ : E k → ℝ) (W : E k → E k) (r δ : ℝ) (j : ℕ) (z : E k)
    (P : E m → E n → E k) : Prop where
  periodic : ∀ i, Function.Periodic P (EuclideanSpace.single i period)
  sheet : Sheet Φ W (Function.uncurry P)
  normal : ∀ θ, FiniteInertia (fderiv ℝ (gradient (fun v => Φ (P θ v))) 0) j 0
  tube : ∀ θ v, ‖v‖ < δ →
    ContDiffAt ℝ ∞ (Function.uncurry P) (θ,v) ∧
    Function.Bijective (fderiv ℝ (Function.uncurry P) (θ,v)) ∧
    ‖P θ v‖ < r ∧ P θ v ≠ z ∧
    ContDiffAt ℝ ∞ Φ (P θ v) ∧ gradient Φ (P θ v) = W (P θ v) ∧
    (gradient (fun u => Φ (P θ u)) v = 0 ↔ v = 0)

lemma of_graph (h : Graph D γ Φ W F G L a d r ε j) (hδ : δ ≤ d/2)
    (hz : ∀ θ v, ‖v‖ < d → D.point θ v ≠ z) :
    Piece Φ W r δ j z (D.chart γ) := by
  refine ⟨D.chart_period h.solution,h.section_data,h.normal_index,fun θ v hv => ?_⟩
  have ht := hv.trans_le hδ
  have hb := h.inside θ ht
  exact ⟨(D.chart_smooth h.solution.smooth).contDiffAt,h.bij θ ht,hb,
    hz θ _ (Solution_bound h.solution ht θ),h.data.potential.smooth _ hb.le,
    h.data.potential.grad _ hb.le,h.normal θ ht⟩

lemma Piece.inertia (h : Piece Φ W r δ j z P) (hδ : 0 < δ) (hp : Potential Φ W r)
    (hc : gradient (energy Φ (Function.uncurry P)) θ = 0) :
    ∃ q l, FiniteInertia (fderiv ℝ (gradient (energy Φ (Function.uncurry P))) θ) q l ∧
      FiniteInertia (fderiv ℝ W (P θ 0)) (j+q) l := by
  have hx := (h.tube θ 0 (by simpa)).2.2.1
  have he : W =ᶠ[𝓝 (P θ 0)] gradient Φ :=
    (continuousAt_id.norm.eventually (gt_mem_nhds hx)).mono fun _ hy => (hp.grad _ hy.le).symm
  exact h.sheet.inertia hc (h.normal θ) he.fderiv_eq

end Corner.PhaseAtlas
