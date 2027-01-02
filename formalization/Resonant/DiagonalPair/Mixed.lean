module
public import Resonant.DiagonalPair.Definite

@[expose] public noncomputable section
namespace Corner.DiagonalPair
open Set Filter Topology MeasureTheory Metric
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 450000
open MovingJet RadialJet BlockSpeed
variable {k n m j l : ℕ} {x y u w : E k} {Φ Ψ : E k → ℝ} {F G Q : E k → E k}
    {a b c d s t r A B C H ε δ η ρ p : ℝ} {J K : E k →L[ℝ] E k} {tor : Bool}
open PairAxes PhaseIndex
variable {D : Axes k m n} {x₁ : E m} {x₂ : E n}

lemma first_negative (hs : Sym J) (h : ‖J - block D b c‖ ≤ a)
    (hb : b ≤ -(2*a)) (hc : 2*a ≤ c) (ha : 0 < a) : index hs = m := by
  apply le_antisymm
  · refine (PhaseIndex.upper hs D.fst.toLinearMap ?_).trans_eq (Reduce.Negative.dim _)
    intro z hz
    linarith [(abs_le.mp (second_bound h (x := z) hz)).1,
      mul_le_mul_of_nonneg_right hc (sq_nonneg ‖D.snd z‖),
      mul_nonneg ha.le (sq_nonneg ‖D.snd z‖)]
  · let T := D.split.symm.toLinearEquiv.toLinearMap.comp (LinearMap.inl ℝ (E m) (E n))
    refine (Reduce.Negative.dim m).symm.trans_le (PhaseIndex.lower hs T ?_)
    intro z hz
    have ht := (abs_le.mp (first_bound h (D.right z 0))).2
    rw [D.left] at ht
    change ⟪J (D.join z 0),D.join z 0⟫ < 0
    linarith [mul_le_mul_of_nonneg_right hb (sq_nonneg ‖z‖),
      mul_pos ha (sq_pos_of_pos (norm_pos_iff.mpr hz))]

lemma second_negative (hs : Sym J) (h : ‖J - block D b c‖ ≤ a)
    (hc : c ≤ -(2*a)) (hb : 2*a ≤ b) (ha : 0 < a) : index hs = n := by
  apply le_antisymm
  · refine (PhaseIndex.upper hs D.snd.toLinearMap ?_).trans_eq (Reduce.Negative.dim _)
    intro z hz
    linarith [(abs_le.mp (first_bound h (x := z) hz)).1,
      mul_le_mul_of_nonneg_right hb (sq_nonneg ‖D.fst z‖),
      mul_nonneg ha.le (sq_nonneg ‖D.fst z‖)]
  · let T := D.split.symm.toLinearEquiv.toLinearMap.comp (LinearMap.inr ℝ (E m) (E n))
    refine (Reduce.Negative.dim n).symm.trans_le (PhaseIndex.lower hs T ?_)
    intro z hz
    have ht := (abs_le.mp (second_bound h (D.left 0 z))).2
    rw [D.right] at ht
    change ⟪J (D.join 0 z),D.join 0 z⟫ < 0
    linarith [mul_le_mul_of_nonneg_right hc (sq_nonneg ‖z‖),
      mul_pos ha (sq_pos_of_pos (norm_pos_iff.mpr hz))]

end Corner.DiagonalPair
