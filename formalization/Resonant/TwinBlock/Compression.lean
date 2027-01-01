module
public import Resonant.TwinBlock.Root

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

lemma compression (h : z.Valid) (ht : z.t*(z.B+z.C) < 0) (α σ : E 2) :
    (family z.D z.mixed).proj α (fderiv ℝ z.model ((family z.D z.mixed).center α)
      ((family z.D z.mixed).inc α σ)) =
      DiagonalPair.block RadialPair.diagonal (plus z) (minus z) σ := by
  change proj z.D α (fderiv ℝ (AxisPlanes.model z.D z.B z.C z.speed)
    ((family z.D z.mixed).center α) (inc z.D α σ)) = _
  rw [proj_apply,center,inc_apply,AxisPlanes.derivative,AxisPlanes.derivative_other]
  simp only [z.D.left,z.D.right,PairCubic.amp,norm_smul,norm_dir,mul_one,
    Real.norm_of_nonneg h.mixed_pos.le,coeff h ht,zero_smul,zero_add,
    normal_apply,real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq,one_pow]
  apply RadialPair.eigen
  · rw [grid.left,CircleNormal.proj_line,real_inner_smul_right,real_inner_smul_right,
      real_inner_self_eq_norm_sq,norm_dir]
    ring
  rw [grid.right,CircleNormal.proj_line,real_inner_smul_right,real_inner_smul_right,
    real_inner_self_eq_norm_sq,norm_dir]
  ring

def block (z : Item) := DiagonalPair.block RadialPair.diagonal (plus z) (minus z)

def Solved (z : Item) (d : ℝ) (γ : E 2 → E 2) :=
  Graph (family z.D z.mixed) γ z.Φ z.W z.F z.model (block z)
    (Real.sqrt d) d z.r z.ε (mixedCount z)

theorem graph (h : Gaps z d) (ht : z.t*(z.B+z.C) < 0) : ∃ γ, Solved z d γ := by
  have hp := h.valid.axis_pos
  have hq := h.valid.mixed_pos
  refine h.toArea.graph ?_ (fun α v hv =>
    jacobian z.D α (hv.trans (by linarith [h.mixed,h.width]))) (h.mixed_robust _)
  exact ⟨Real.sqrt_pos.mpr h.width,h.toArea.pos,fun α =>
      (length _ hq α).trans (by unfold PairWindow.size; linarith),
    h.valid.data.model,vanishes h.valid ht,
    DiagonalPair.lower _ h.same h.opposite (Real.sqrt_pos.mpr h.width),
    compression h.valid ht⟩

end Corner.TwinBlock
