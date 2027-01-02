module
public import Resonant.TwinPlanes.Regular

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

lemma center (D : PairAxes.Two) (R : ℝ) (α : E 2) : (family D R).center α =
    D.join (R • dir (grid.fst α)) (R • dir (grid.snd α)) := rfl

lemma length (D : PairAxes.Two) (hR : 0 < R) (α : E 2) :
    ‖(family D R).center α‖ ≤ 2*R := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [center,D.norm_join,norm_smul,norm_smul,norm_dir,norm_dir,Real.norm_of_nonneg hR.le]
  nlinarith

lemma coeff (h : z.Valid) (ht : z.t*(z.B+z.C) < 0) :
    z.speed + (z.B*z.mixed^2+z.C*z.mixed^2)/2 = 0 := by
  have he := h.mixed_sq
  rw [mul_neg_iff] at ht
  rcases ht with ⟨ht,hs⟩|⟨ht,hs⟩
  · rw [abs_of_neg hs] at he
    rw [Item.speed,DilateField.sign,ite_eq_right (not_lt_of_ge ht.le)]
    linarith
  rw [abs_of_pos hs] at he
  rw [Item.speed,DilateField.sign,ite_eq_left ht]
  linarith

lemma vanishes (h : z.Valid) (ht : z.t*(z.B+z.C) < 0) (α : E 2) :
    z.model ((family z.D z.mixed).center α) = 0 := by
  change AxisPlanes.model z.D z.B z.C z.speed _ = 0
  rw [center]
  apply z.D.ext
  · rw [AxisPlanes.value,PairCubic.amp,z.D.left,z.D.right,norm_smul,norm_smul,
      norm_dir,norm_dir,mul_one,Real.norm_of_nonneg h.mixed_pos.le,
      coeff h ht,zero_smul,map_zero]
  rw [AxisPlanes.other,PairCubic.amp,z.D.left,z.D.right,norm_smul,norm_smul,
    norm_dir,norm_dir,mul_one,Real.norm_of_nonneg h.mixed_pos.le,
    coeff h ht,zero_smul,map_zero]

end Corner.TwinBlock
