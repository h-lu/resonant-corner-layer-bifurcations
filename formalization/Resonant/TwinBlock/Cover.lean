module
public import Resonant.TwinBlock.Compression

@[expose] public noncomputable section
namespace Corner.TwinBlock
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
open TwinPlanes PairRegime PairGaps
variable {z : Item}

lemma cover (h : PairBranches.Both z d ‖z.D.fst ξ‖ ‖z.D.snd ξ‖) :
    ∃ α σ, Fundamental α ∧ ‖σ‖ < d ∧ (family z.D z.mixed).point α σ = ξ := by
  obtain ⟨θ,y,ht,hy,he⟩ := CircleNormal.cover h.2.1
  obtain ⟨φ,w,hp,hw,hg⟩ := CircleNormal.cover h.2.2
  refine ⟨grid.join θ φ,grid.join y w,?_,?_,?_⟩
  · rwa [RadialPair.domain,grid.left,grid.right,and_iff_right ht]
  · have hd : 0 < d := by linarith [norm_nonneg y]
    apply lt_of_pow_lt_pow_left₀ 2 hd.le
    rw [grid.norm_join]
    nlinarith [norm_nonneg y,norm_nonneg w]
  simp only [point,grid.left,grid.right,he,hg,z.D.recover]

end Corner.TwinBlock
