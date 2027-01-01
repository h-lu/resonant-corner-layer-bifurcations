module
public import Resonant.Azimuthal.Smooth

@[expose] public noncomputable section
namespace Corner.Azimuthal
open Set Filter Topology MeasureTheory Meridian JetPull CylinderOp
open scoped Classical ContDiff InnerProductSpace ComplexConjugate NNReal
set_option autoImplicit false
set_option maxHeartbeats 450000
variable {M : Cylinder} {S : Meridian.Scale} {h b z x t : ℝ} {m n : ℤ} {a d : ℂ}
  {F G : CylinderOp.Space} {f g : ℝ → ℂ} {u v : Wave} {p : Slot} {J : Finset ℤ}
  {l : ℕ} {𝓜 : Fin l → Cylinder} {φ ψ : Slot → ℝ} {V W : Fin l → Slot → ℝ}
  {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {A : X × ℝ → ℂ} {q : X}

lemma interval (m : ℤ) (f : ℝ → ℂ) :
    coeff m f = (period:ℂ)⁻¹ * ∫ t in (0:ℝ)..period, harm (-m) t * f t := by
  rw [coeff,intervalIntegral.integral_of_le positive.le,← integral_Ico_eq_integral_Ioc]
  simp only [harm,fourier_neg,starRingEnd_apply]

lemma parts (hf : ContDiff ℝ ∞ f) (hp : Function.Periodic f period) (m : ℤ) :
    coeff m (deriv f) = Complex.I * m * coeff m f := by
  have he := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (a := 0) (b := period) (u := harm (-m)) (v := f)
    (u' := fun t => Complex.I * (-m:ℤ) * harm (-m) t) (v' := deriv f)
    (fun t _ => harm_deriv _ t) (fun t _ => (hf.differentiable (by simp) t).hasDerivAt)
    ((continuous_const.mul (harm_smooth _).continuous).intervalIntegrable _ _)
    ((contDiff_infty_iff_deriv.mp hf).2.continuous.intervalIntegrable _ _)
  have hu : harm (-m) period = harm (-m) 0 := by simpa using harm_periodic (-m) 0
  have hv : f period = f 0 := by simpa using hp 0
  simp only [hu,hv,sub_self,zero_sub,mul_assoc,intervalIntegral.integral_const_mul,Int.cast_neg] at he
  rw [interval,interval,he]
  ring

lemma twice (hf : ContDiff ℝ ∞ f) (hp : Function.Periodic f period) (m : ℤ) :
    coeff m (deriv (deriv f)) = -((m:ℂ)^2) * coeff m f := by
  rw [parts (contDiff_infty_iff_deriv.mp hf).2 (Strip.deriv_periodic hp),parts hf hp]
  linear_combination (m:ℂ)^2 * coeff m f * Complex.I_sq

lemma smooth_read (hf : ContDiff ℝ ∞ F) (m : ℤ) :
    ContDiff ℝ ∞ (Function.uncurry (read F m)) :=
  avg (A := F ∘ PacketMass.point)
    (hf.comp ((contDiff_fst.fst).prodMk (contDiff_fst.snd.prodMk contDiff_snd))) m

lemma read_z (hf : ContDiff ℝ ∞ F) (m : ℤ) (z x : ℝ) :
    dz (read F m) z x = coeff m (fun t => dz (slice F t) z x) :=
  avg_deriv (D := fun p => F (p.1,x,p.2))
    (hf.comp (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd))) m z

lemma read_x (hf : ContDiff ℝ ∞ F) (m : ℤ) (z x : ℝ) :
    dx (read F m) z x = coeff m (fun t => dx (slice F t) z x) :=
  avg_deriv (D := fun p => F (z,p)) (hf.comp (contDiff_const.prodMk contDiff_id)) m x

end Corner.Azimuthal
