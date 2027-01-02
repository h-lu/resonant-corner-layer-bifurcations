module
public import Resonant.NearZero.Central

@[expose] public noncomputable section
namespace Corner.RootAnnulus
open Set Filter Topology MeasureTheory Metric
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 450000
open MovingJet RadialJet BlockSpeed
variable {k n m j l : ℕ} {x y u w : E k} {Φ Ψ : E k → ℝ} {F G Q : E k → E k}
    {a b c d s t r A B C H ε δ η ρ p : ℝ} {J K : E k →L[ℝ] E k} {tor : Bool}
open DilateField PhaseIndex
variable {W : E k → E k} {z : E k}
open NearZero
variable {R : ℝ}

def radius (a b : ℝ) := Real.sqrt (a/(4*b))

lemma positive (ha : 0 < a) (hb : 0 < b) : 0 < radius a b := by
  unfold radius
  positivity

lemma square (ha : 0 < a) (hb : 0 < b) : 4*b*(radius a b)^2 = a := by
  rw [radius,Real.sq_sqrt (by positivity),mul_div_cancel₀ _ (by positivity)]

lemma radial_form (a b : ℝ) (x : E k) :
    base (radial b) a x = (a + 4*b*‖x‖^2) • x := by
  rw [base,radial,add_smul]

lemma far (h : DilateField.Comparison F (base (radial b) s) r ε)
    (hd : 0 < d) (hx : d ≤ ‖x‖) (hr : ‖x‖ ≤ r) (hz : F x = 0) :
    |s+4*b*‖x‖^2| ≤ ε * (d⁻¹+1+‖x‖^2) := by
  have hm := h.value hr
  rw [hz,zero_sub,norm_neg,radial_form,norm_smul,Real.norm_eq_abs] at hm
  apply le_of_mul_le_mul_right _ (hd.trans_le hx)
  have he := mul_le_mul_of_nonneg_left ((one_le_inv_mul₀ hd).mpr hx) h.nonneg
  linarith

lemma estimate {x : ℝ} (he : 0 ≤ ε) (he' : ε ≤ 2*b) (hs : |s| = a)
    (hr : 4*b*R^2 = a)
    (hx : |s+4*b*x^2| ≤ ε*(d⁻¹+1+x^2)) :
    |s+4*b*x^2| ≤ 2*ε*(d⁻¹+1+R^2) := by
  have hm : 4*b*(x^2-R^2) ≤ |s+4*b*x^2| := by
    linarith [neg_le_abs s,le_abs_self (s+4*b*x^2)]
  by_cases hh : x^2 ≤ R^2
  · linarith [mul_le_mul_of_nonneg_left hh he,abs_nonneg (s+4*b*x^2)]
  linarith [mul_le_mul_of_nonneg_right he' (sub_nonneg.mpr (le_of_not_ge hh))]

lemma identify {x : ℝ} (hb : 0 < b) (hR : 0 < R) (hr : 4*b*R^2 = a)
    (hδ : 0 < δ) (hx : 0 ≤ x)
    (hh : |DilateField.sign a t + 4*b*x^2| < min a (4*b*R*δ)) :
    t < 0 ∧ |x-R| < δ := by
  have ht : t < 0 := by
    by_contra hn
    rw [DilateField.sign,ite_eq_right hn] at hh
    linarith [(lt_min_iff.mp hh).1,le_abs_self (a+4*b*x^2),show 0 ≤ b*x^2 by positivity]
  rw [DilateField.sign,ite_eq_left ht] at hh
  have hz := (lt_min_iff.mp hh).2
  have he : -a+4*b*x^2 = 4*b*(x+R)*(x-R) := by rw [← hr]; ring
  rw [he,abs_mul,abs_of_pos (by positivity : 0 < 4*b*(x+R))] at hz
  exact ⟨ht,lt_of_mul_lt_mul_left
    (hz.trans_le (by nlinarith [show 0 ≤ 4*b*x*δ by positivity]))
    (by positivity : 0 ≤ 4*b*(x+R))⟩

end Corner.RootAnnulus
