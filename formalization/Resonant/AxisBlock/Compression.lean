module
public import Resonant.AxisPlanes.Regular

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

lemma center (D : PairAxes.Two) (R : ℝ) (θ : E 1) :
    (family D R).center θ = D.join (R • dir θ) 0 := rfl

lemma norm_center (D : PairAxes.Two) (hR : 0 < R) (θ : E 1) :
    ‖(family D R).center θ‖ = R := by
  apply (sq_eq_sq₀ (norm_nonneg _) hR.le).mp
  rw [center,D.norm_join,norm_smul,norm_dir,mul_one,Real.norm_of_nonneg hR.le]
  simp

lemma vanishes (D : PairAxes.Two) (h : z.Valid) (ht : z.t < 0)
    (he : z.model = model D z.B z.C z.speed) (θ : E 1) :
    z.model ((family D z.axis).center θ) = 0 := by
  have hs : z.speed = -z.a := ite_eq_left ht
  rw [he,center]
  apply D.ext
  · rw [AxisPlanes.value,PairCubic.amp,D.left,D.right,norm_smul,norm_dir,mul_one,
      Real.norm_of_nonneg h.axis_pos.le,h.axis_sq,hs]
    simp
  rw [other,D.right,smul_zero,map_zero]

lemma compression (D : PairAxes.Two) (h : z.Valid) (ht : z.t < 0)
    (he : z.model = model D z.B z.C z.speed) (θ : E 1) (v : E 3) :
    (family D z.axis).proj θ (fderiv ℝ z.model ((family D z.axis).center θ)
      ((family D z.axis).inc θ v)) =
      DiagonalPair.block plane3 (PairGaps.radial z) (transverse z) v := by
  have hs : z.speed = -z.a := ite_eq_left ht
  change proj D θ (fderiv ℝ z.model ((family D z.axis).center θ) (inc D θ v)) = _
  rw [he,proj_apply,center,inc_apply,DiagonalPair.apply,AxisPlanes.derivative,derivative_other]
  simp only [D.left,D.right,PairCubic.amp,norm_smul,norm_dir,mul_one,
    Real.norm_of_nonneg h.axis_pos.le,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,
    zero_add,add_zero,inner_zero_left,smul_zero,hs]
  congr 1
  · apply line.injective
    rw [CircleNormal.proj_line,h.axis_sq,show -z.a + 2*z.a/2 = 0 by ring,zero_smul,zero_add,
      normal_apply,real_inner_smul_left,real_inner_smul_right,real_inner_smul_right,
      real_inner_smul_right,real_inner_self_eq_norm_sq,norm_dir,map_smul,smul_eq_mul,
      PairGaps.radial,← h.axis_sq]
    ring
  · congr 1
    unfold transverse
    linarith [h.axis_sq]

end Corner.AxisBlock
