module
public import Resonant.PairCubic.Energy

@[expose] public noncomputable section
namespace Corner.PairCubic
open Set Filter Topology MeasureTheory Metric
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 450000
open MovingJet RadialJet BlockSpeed
variable {k n m j l : ℕ} {x y u w : E k} {Φ Ψ : E k → ℝ} {F G Q : E k → E k}
    {a b c d s t r A B C H ε δ η ρ p : ℝ} {J K : E k →L[ℝ] E k} {tor : Bool}
open PairAxes
variable {D : PairAxes.Two} {z w₀ : E 4} {v₁ v₂ u₁ u₂ : E 2} {α β : ℂ}

lemma size (D : PairAxes.Two) (B C : ℝ) (z : E 4) :
    4*‖field D B C z‖^2 = ‖z‖^2 *
      (B^2*(‖D.fst z‖^2 - ‖D.snd z‖^2)^2 + (B+C)^2*‖D.fst z‖^2*‖D.snd z‖^2) := by
  rw [field,D.norm_join,norm_smul,norm_smul,mul_pow,mul_pow,Real.norm_eq_abs,Real.norm_eq_abs,
    sq_abs,sq_abs,D.norm_sq z]
  unfold amp
  ring

lemma scalar_bound {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ha : 0 < a) (hb : a ≤ B) (hc : a ≤ |B+C|) :
    a^2 * (x+y)^2 ≤ 4*(B^2*(x-y)^2 + (B+C)^2*x*y) := by
  have h₁ : a^2 ≤ 4*B^2 := by nlinarith
  have h₂ : a^2 ≤ (B+C)^2 := by rw [← sq_abs (B+C)]; gcongr
  rw [show a^2 * (x+y)^2 = a^2*(x-y)^2 + 4*a^2*x*y by ring,
    mul_add,← mul_assoc 4 (B^2),← mul_assoc 4 ((B+C)^2*x),← mul_assoc 4 ((B+C)^2)]
  gcongr

lemma lower (D : PairAxes.Two) (ha : 0 < a) (hb : a ≤ B) (hc : a ≤ |B+C|) (z : E 4) :
    (a/4)*‖z‖^3 ≤ ‖field D B C z‖ := by
  have he := scalar_bound (sq_nonneg ‖D.fst z‖) (sq_nonneg ‖D.snd z‖) ha hb hc
  rw [← D.norm_sq] at he
  have hh := mul_le_mul_of_nonneg_left he (sq_nonneg ‖z‖)
  have hj : ((a/4)*‖z‖^3)^2 ≤ ‖field D B C z‖^2 := by
    linarith [size D B C z]
  nlinarith [norm_nonneg (field D B C z)]

lemma zero (D : PairAxes.Two) (B C : ℝ) : field D B C 0 = 0 := by
  simp [field,Axes.join]

lemma homogeneous (D : PairAxes.Two) (B C t : ℝ) (z : E 4) :
    field D B C (t • z) = t^3 • field D B C z := by
  apply D.ext <;> simp only [field,map_smul,Axes.left,Axes.right,amp,norm_smul,mul_pow,
    Real.norm_eq_abs,sq_abs,smul_smul] <;> congr 1 <;> ring

end Corner.PairCubic
