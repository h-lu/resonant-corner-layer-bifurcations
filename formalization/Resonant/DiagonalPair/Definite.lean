module
public import Resonant.DiagonalPair.Block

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

lemma pos (h : ‖J - block D b c‖ ≤ a) (hb : 2*a ≤ b) (hc : 2*a ≤ c)
    (ha : 0 < a) (hx : x ≠ 0) : 0 < ⟪J x,x⟫ := by
  have hp := mul_pos ha (sq_pos_of_pos (norm_pos_iff.mpr hx))
  rw [D.norm_sq] at hp
  linarith [(abs_le.mp (estimate h x)).1,mul_le_mul_of_nonneg_right hb (sq_nonneg ‖D.fst x‖),
    mul_le_mul_of_nonneg_right hc (sq_nonneg ‖D.snd x‖)]

lemma neg (h : ‖J - block D b c‖ ≤ a) (hb : b ≤ -(2*a)) (hc : c ≤ -(2*a))
    (ha : 0 < a) (hx : x ≠ 0) : ⟪J x,x⟫ < 0 := by
  have hp := mul_pos ha (sq_pos_of_pos (norm_pos_iff.mpr hx))
  rw [D.norm_sq] at hp
  linarith [(abs_le.mp (estimate h x)).2,mul_le_mul_of_nonneg_right hb (sq_nonneg ‖D.fst x‖),
    mul_le_mul_of_nonneg_right hc (sq_nonneg ‖D.snd x‖)]

lemma first_bound (h : ‖J - block D b c‖ ≤ a) (hx : D.snd x = 0) :
    |⟪J x,x⟫ - b*‖D.fst x‖^2| ≤ a*‖D.fst x‖^2 := by
  simpa [hx] using estimate h x

lemma second_bound (h : ‖J - block D b c‖ ≤ a) (hx : D.fst x = 0) :
    |⟪J x,x⟫ - c*‖D.snd x‖^2| ≤ a*‖D.snd x‖^2 := by
  simpa [hx] using estimate h x

end Corner.DiagonalPair
