module
public import Resonant.PairGaps.Eigen

@[expose] public noncomputable section
namespace Corner.PairGaps
open Set Filter Topology MeasureTheory Metric
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 450000
open MovingJet RadialJet BlockSpeed
variable {k n m j l : ℕ} {x y u w : E k} {Φ Ψ : E k → ℝ} {F G Q : E k → E k}
    {a b c d s t r A B C H ε δ η ρ p : ℝ} {J K : E k →L[ℝ] E k} {tor : Bool}
open Away Isolate
variable {ι κ : Type} {R : Regime ι} {S : Regime κ} {f g q : ι → ℝ}
  {v₀ : ι → E k} {b₀ : Bool} {i₀ : κ → ι}
open SlowScale PairRegime
variable {u : ι → Item} {z : Item}
variable {ξ η : E 4} {X Y : ι → E 4} {v : Item}
open PhaseFiber PairDerivative
variable {D : PhaseFiber.Family 4 m n} {L : E n →L[ℝ] E n} {γ : E m → E n}
open PairWindow DiagonalPair

theorem gaps (h : PairRegime.Family R u) : ∀ᶠ i in R.l, Gaps (u i) (R.h i) := by
  have h₁ : Slow R (fun i => (radial (u i))⁻¹) := by
    simp only [radial,mul_inv]
    exact (Slow.const _ _).mul h.ai
  have h₂ : Slow R (fun i => (transverse (u i))⁻¹) := by
    have ht : Slow R (fun i => ((u i).C - (u i).B)⁻¹) := by
      apply h.minus.mono
      exact Eventually.of_forall fun i => by rw [abs_inv,abs_inv,abs_sub_comm]
    simp only [transverse,mul_inv,inv_div,← inv_pow]
    exact ((Slow.const _ _).div ht).mul (h.axis_inv.pow 2)
  have h₃ : Slow R (fun i => (plus (u i))⁻¹) := by
    simp only [plus,mul_inv,← inv_pow]
    exact h.plus.mul (h.mixed_inv.pow 2)
  have h₄ : Slow R (fun i => (minus (u i))⁻¹) := by
    simp only [minus,mul_inv,← inv_pow]
    exact h.minus.mul (h.mixed_inv.pow 2)
  have ha := large h₁ (h.valid.mono fun _ hi => mul_ne_zero two_ne_zero hi.pos.ne')
  have hb := large h₂ (h.valid.mono fun i hi => mul_ne_zero
    (div_ne_zero (sub_ne_zero.mpr (sub_ne_zero.mp hi.minus).symm) two_ne_zero)
    (pow_ne_zero 2 hi.axis_pos.ne'))
  have hc := large h₃ (h.valid.mono fun _ hi => mul_ne_zero hi.plus (pow_ne_zero 2 hi.mixed_pos.ne'))
  have hd := large h₄ (h.valid.mono fun _ hi => mul_ne_zero hi.minus (pow_ne_zero 2 hi.mixed_pos.ne'))
  filter_upwards [PairWindow.area h,ha,hb,hc,hd] with i he he₁ he₂ he₃ he₄
  exact ⟨he,he₁,he₂,he₃,he₄⟩

lemma mul_sign {x b : ℝ} (hb : 0 < b) : x*b < 0 ↔ x < 0 := by
  simpa only [zero_mul] using (show x*b < 0*b ↔ x < 0 from mul_lt_mul_iff_left₀ hb)

def axisCount (z : Item) : ℕ := if z.C < z.B then 2 else 0
def mixedCount (z : Item) : ℕ := (if z.B+z.C < 0 then 1 else 0) + (if z.B-z.C < 0 then 1 else 0)

lemma Gaps.axis_robust (h : Gaps z d) (P : PairAxes.Three) :
    Robust (block P (radial z) (transverse z)) (Real.sqrt d) (axisCount z) := by
  have hb : 0 < radial z := mul_pos two_pos h.valid.pos
  have he : transverse z < 0 ↔ z.C < z.B := by
    rw [transverse,mul_sign (sq_pos_of_pos h.valid.axis_pos),
      div_lt_iff₀ two_pos,zero_mul,sub_neg]
  simpa only [ite_eq_right (not_lt_of_ge hb.le),he,zero_add,axisCount] using
    robust P (Real.sqrt_pos.mpr h.width) h.axial h.lateral

lemma Gaps.mixed_robust (h : Gaps z d) (P : PairAxes.PairLines) :
    Robust (block P (plus z) (minus z)) (Real.sqrt d) (mixedCount z) := by
  simpa only [mixedCount,plus,minus,mul_sign (sq_pos_of_pos h.valid.mixed_pos)] using
    robust P (Real.sqrt_pos.mpr h.width) h.same h.opposite

end Corner.PairGaps
