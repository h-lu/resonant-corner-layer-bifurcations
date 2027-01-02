module
public import Resonant.Meridian.Product

@[expose] public noncomputable section
namespace Corner.Meridian
open Set Filter Topology MeasureTheory
open scoped ContDiff Classical ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 350000
variable {f g w u : Wave} {U V W : WaveJet} {M : Cylinder} {v : Normal}
  {a b c h z x t ε : ℝ} {s : ℂ} {i j k m n : ℕ} {p q : ℝ × ℝ}

variable {y y' w₀ : H}
variable {F G : Line} {d e : ℝ → ℂ} {l r : ℤ}


def harm (l : ℤ) (x : ℝ) : ℂ := @fourier period l (x : AddCircle period)

lemma harm_smooth (l : ℤ) : ContDiff ℝ ∞ (harm l) := by
  unfold harm
  simp only [fourier_coe_apply]
  have hr : ContDiff ℝ ∞ (fun x : ℝ => (x:ℂ)) := Complex.ofRealCLM.contDiff
  fun_prop

lemma harm_periodic (l : ℤ) : Function.Periodic (harm l) period := by
  intro x
  simp only [harm,AddCircle.coe_add,AddCircle.coe_period,add_zero]

lemma harm_norm (l : ℤ) (x : ℝ) : ‖harm l x‖ = 1 := by
  exact Circle.norm_coe (AddCircle.toCircle (l • (x : AddCircle period)))

lemma harm_deriv (l : ℤ) (x : ℝ) :
    HasDerivAt (harm l) (Complex.I * l * harm l x) x := by
  have he : 2 * (Real.pi:ℂ) * Complex.I * l / (period:ℂ) = Complex.I * l := by
    rw [div_eq_iff period_ne]
    unfold period
    push_cast
    ring
  unfold harm
  simpa only [he] using hasDerivAt_fourier period l x

lemma harm_orth (l r : ℤ) :
    (∫ x in Ico 0 period, star (harm l x) * harm r x) =
      if l = r then (period : ℂ) else 0 := by
  let : Fact (0 < period) := ⟨positive⟩
  have he := fourierCoeff_eq_intervalIntegral (⇑(@fourier period r)) l 0
  rw [fourierCoeff_fourier,Pi.single_apply,zero_add] at he
  simp only [fourier_neg,smul_eq_mul,Complex.real_smul,Complex.ofReal_div,Complex.ofReal_one,
    intervalIntegral.integral_of_le positive.le] at he
  rw [integral_Ico_eq_integral_Ioc]
  rw [one_div,← div_eq_inv_mul,eq_div_iff period_ne] at he
  split_ifs at * <;> simpa only [harm,starRingEnd_apply,zero_mul,one_mul] using he.symm

lemma harm_total (hd : MemLp d 2 circleMeasure)
    (ho : ∀ l, (∫ x in Ico 0 period, star (harm l x)*d x) = 0) :
    d =ᵐ[circleMeasure] 0 := by
  have hc (l : ℤ) : fourierCoeffOn positive d l = 0 := by
    rw [fourierCoeffOn_eq_integral]
    simp only [fourier_neg,starRingEnd_apply]
    simp only [fourier_coe_apply,sub_zero,intervalIntegral.integral_of_le positive.le,← integral_Ico_eq_integral_Ioc,
      smul_eq_mul]
    simpa only [harm,fourier_coe_apply] using (congrArg ((1 / period) • ·) (ho l)).trans (smul_zero _)
  have hi : MemLp d 2 (volume.restrict (Ioc 0 period)) := by
    rw [← Measure.restrict_congr_set Ico_ae_eq_Ioc]; exact hd
  have he := tsum_sq_fourierCoeffOn positive hi
  simp only [hc,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,tsum_zero,
    sub_zero,smul_eq_mul,intervalIntegral.integral_of_le positive.le,← integral_Ico_eq_integral_Ioc] at he
  have hk : (∫ x, ‖d x‖^2 ∂circleMeasure) = 0 :=
    (mul_eq_zero.mp he.symm).resolve_left (inv_ne_zero positive.ne')
  have ha := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg ‖d x‖) (hd.integrable_norm_pow (by decide))).mp hk
  simpa only [Pi.zero_apply,EventuallyEq, sq_eq_zero_iff,norm_eq_zero] using ha


end Corner.Meridian
