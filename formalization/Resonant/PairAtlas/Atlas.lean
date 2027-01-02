module
public import Resonant.PairAtlas.Separation
public import Resonant.PairDerivative.Center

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

lemma assemble (h : Bundle z d γ₀ γ₁ γ₂) (hc : NearZero.Center z.W d z.t ξ)
    (hl : ∀ x ∈ EndCriteria.roots z.W z.r, PairBranches.Located z d x) :
    Atlas z.Φ z.W z.r (d/2) ξ true z.t z.B z.C (coords z γ₀ γ₁ γ₂) := by
  refine ⟨half_pos h.gaps.width,?_,inj h,?_⟩
  · intro i hi
    fin_cases i
    · exact of_graph (h.first hi) le_rfl (fun θ _ hv => away z.D h.gaps hc.1 θ hv)
    · exact of_graph (h.second hi) le_rfl
        (fun θ _ hv => away (AxisPlanes.flip z.D) h.gaps hc.1 θ hv)
    · exact of_graph (h.mixed hi) le_rfl (fun α _ hv => distant h.gaps hc.1 α hv)
  · intro x hx
    rcases hl x hx.1 with hn|hf|hs|hm
    · exact (hx.2 (hc.2.2.1 x hn hx.1.2)).elim
    · obtain ⟨θ,v,hθ,hv,he⟩ := AxisBlock.cover (z := z) (ξ := x) z.D hf
      have H := h.first hf.1
      unfold AxisBlock.Solved at H
      exact ⟨⟨0,θ⟩,hf.1,hθ,H.capture hx.1.2 hv.le he⟩
    · obtain ⟨θ,v,hθ,hv,he⟩ := AxisBlock.cover (z := z) (ξ := x) (AxisPlanes.flip z.D) hs
      have H := h.second hs.1
      unfold AxisBlock.Solved at H
      exact ⟨⟨1,θ⟩,hs.1,hθ,H.capture hx.1.2 hv.le he⟩
    · obtain ⟨α,v,hα,hv,he⟩ := TwinBlock.cover (z := z) (ξ := x) hm
      have H := h.mixed hm.1
      unfold TwinBlock.Solved at H
      exact ⟨⟨2,α⟩,hm.1,hα,H.capture hx.1.2 hv.le he⟩

theorem criterion : PairRegime.Criterion := by
  intro ι R u h
  filter_upwards [PairGaps.gaps h,PairDerivative.central_root h,PairBranches.cover h]
    with i hg hh hl
  obtain ⟨x,hx,hc⟩ := hh
  obtain ⟨γ₀,γ₁,γ₂,hb⟩ := bundle hg
  exact (assemble hb hc hl).complete hg.valid.data.potential hc hx

end Corner.PairAtlas
