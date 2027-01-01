module
public import Resonant.Diameter.Upper
@[expose] public noncomputable section
namespace Corner.Diameter
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical RealInnerProductSpace ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 390000
variable {n : ℕ} {x y z u : E n} {K S T : Set (E n)} {a b c t r R : ℝ}
open MeasureTheory.Measure
variable {μ : Measure (E n)} [μ.IsAddHaarMeasure]

lemma unit_eq (n : ℕ) : μH[(n:ℝ)] (unit n) = (2:ℝ≥0∞)^n := by
  apply le_antisymm (upper_unit n)
  by_cases hn : n = 0
  · subst n
    rw [Nat.cast_zero,pow_zero]
    exact one_le_hausdorffMeasure_zero_of_nonempty (nonempty_ball.mpr one_pos)
  let : NeZero n := ⟨hn⟩
  exact lower

lemma scalar (n : ℕ) :
    (↑(addHaarScalarFactor (volume : Measure (E n)) μH[(n:ℝ)]) : ℝ≥0∞) =
      ENNReal.ofReal (omega n / 2^n) := by
  have he := congrArg (fun ν : Measure (E n) => ν (unit n))
    (isAddLeftInvariant_eq_smul (volume : Measure (E n)) μH[(n:ℝ)])
  simp only [ENNReal.smul_def,_root_.smul_apply,smul_eq_mul] at he
  apply (ENNReal.mul_left_inj (positive_unit (μH[(n:ℝ)] : Measure (E n))) (finite_unit _)).mp
  rw [← he,unit_eq,ENNReal.ofReal_div_of_pos (by positivity),
    ENNReal.ofReal_pow zero_le_two,ENNReal.ofReal_ofNat,ENNReal.div_mul_cancel
      (by positivity) (by finiteness)]
  exact (ENNReal.ofReal_toReal (finite_unit _)).symm

/-- The frozen area measure uses the same normalization as the area formula. -/
theorem area_eq (n : ℕ) : area n = μHE[n-1] := by
  rw [euclideanHausdorffMeasure_def,ENNReal.smul_def,scalar,area]


end Corner.Diameter
