module
public import Resonant.PacketMass.Physical

@[expose] public noncomputable section
namespace Corner.Azimuthal
open Set Filter Topology MeasureTheory Meridian JetPull CylinderOp
open scoped Classical ContDiff InnerProductSpace ComplexConjugate NNReal
set_option autoImplicit false
set_option maxHeartbeats 450000
variable {M : Cylinder} {S : Scale} {h b z x t : ℝ} {m n : ℤ} {a d : ℂ}
  {F G : CylinderOp.Space} {f g : ℝ → ℂ} {u v : Wave} {p : Slot} {J : Finset ℤ}
  {l : ℕ} {𝓜 : Fin l → Cylinder} {φ ψ : Slot → ℝ} {V W : Fin l → Slot → ℝ}
  {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {A : X × ℝ → ℂ} {q : X}

def coeff (m : ℤ) (f : ℝ → ℂ) :=
  (period:ℂ)⁻¹ * ∫ t in Ico 0 period, star (harm m t) * f t

def read (F : CylinderOp.Space) (m : ℤ) : Wave :=
  fun z x => coeff m (fun t => F (z,x,t))

lemma coeff_eq (m : ℤ) (f : ℝ → ℂ) : coeff m f = fourierCoeffOn positive f m := by
  rw [fourierCoeffOn_eq_integral]
  simp only [coeff,harm,fourier_neg,starRingEnd_apply]
  simp only [fourier_coe_apply,sub_zero,
    intervalIntegral.integral_of_le positive.le,← integral_Ico_eq_integral_Ioc,smul_eq_mul,
    Complex.real_smul,one_div,Complex.ofReal_inv]

lemma int (hf : Continuous f) (m : ℤ) :
    Integrable (fun t => star (harm m t) * f t) circleMeasure :=
  (((harm_smooth m).continuous.star.mul hf).integrableOn_Icc).mono_set Ico_subset_Icc_self

lemma sub (hf : Continuous f) (hg : Continuous g) (m : ℤ) :
    coeff m (fun t => f t - g t) = coeff m f - coeff m g := by
  simp only [coeff,mul_sub,integral_sub (int hf m) (int hg m)]

lemma mul (m : ℤ) (a : ℂ) (f : ℝ → ℂ) :
    coeff m (fun t => a * f t) = a * coeff m f := by
  simp only [coeff,mul_left_comm _ a,integral_const_mul]

lemma neg (m : ℤ) (f : ℝ → ℂ) (hf : ∀ t, star (f t) = f t) :
    coeff (-m) f = star (coeff m f) := by
  rw [coeff,coeff,star_mul,star_inv₀,show star (period:ℂ) = period by simp,
    mul_comm (star _),
    Complex.star_def,← integral_conj]
  refine congrArg (_ * ·) (integral_congr_ae (Eventually.of_forall fun t => ?_))
  simp only [starRingEnd_apply,star_mul,hf,star_star,harm,fourier_neg,mul_comm (f t)]

lemma const (hn : m ≠ 0) (a : ℂ) : coeff m (fun _ => a) = 0 := by
  have he := harm_orth m 0
  have hu : (∫ x in Ico 0 period, star (harm m x)) = 0 := by
    simpa only [harm,fourier_zero,Pi.one_apply,mul_one,ite_eq_right hn] using he
  rw [coeff,integral_mul_const,hu,zero_mul,mul_zero]

end Corner.Azimuthal
