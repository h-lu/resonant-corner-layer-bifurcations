module
public import Resonant.AxisBlock.Compression

@[expose] public noncomputable section
namespace Corner.AxisBlock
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
open AxisPlanes PairRegime PairGaps
variable {z : Item}

def block (z : Item) := DiagonalPair.block plane3 (PairGaps.radial z) (transverse z)

def Solved (D : PairAxes.Two) (z : Item) (d : ℝ) (γ : E 1 → E 3) :=
  Graph (family D z.axis) γ z.Φ z.W z.F z.model (block z)
    (Real.sqrt d) d z.r z.ε (axisCount z)

theorem graph (D : PairAxes.Two) (h : Gaps z d) (ht : z.t < 0)
    (he : z.model = model D z.B z.C z.speed) : ∃ γ, Solved D z d γ := by
  have hp := h.valid.axis_pos
  have hq := h.valid.mixed_pos
  refine h.toArea.graph ?_ (fun θ v hv =>
    jacobian D θ (hv.trans (by linarith [h.axis,h.width]))) (h.axis_robust _)
  exact ⟨Real.sqrt_pos.mpr h.width,h.toArea.pos,fun θ => by
      rw [norm_center _ hp,PairWindow.size]; linarith,
    h.valid.data.model,vanishes D h.valid ht he,
    DiagonalPair.lower _ h.axial h.lateral (Real.sqrt_pos.mpr h.width),
    compression D h.valid ht he⟩

lemma cover (D : PairAxes.Two) (h : PairBranches.One z d ‖D.fst ξ‖ ‖D.snd ξ‖) :
    ∃ θ v, Fundamental θ ∧ ‖v‖ < d ∧ (family D z.axis).point θ v = ξ := by
  obtain ⟨θ,y,ht,hy,he⟩ := CircleNormal.cover h.2.1
  refine ⟨θ,plane3.join y (D.snd ξ),ht,?_,?_⟩
  · have hd : 0 < d := by linarith [norm_nonneg y]
    apply lt_of_pow_lt_pow_left₀ 2 hd.le
    rw [plane3.norm_join]
    nlinarith [norm_nonneg y,norm_nonneg (D.snd ξ),h.2.2]
  rw [point,plane3.left,plane3.right,he,D.recover]

end Corner.AxisBlock
