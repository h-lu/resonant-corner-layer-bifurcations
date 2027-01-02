module
public import Resonant.AngularMass.Domain

@[expose] public noncomputable section
namespace Corner.AngularMass
open Set Filter Topology MeasureTheory Meridian JetPull CylinderOp
open scoped Classical ContDiff InnerProductSpace ComplexConjugate NNReal
set_option autoImplicit false
set_option maxHeartbeats 450000
variable {M : Cylinder} {S : Meridian.Scale} {h b z x t : ℝ} {m n : ℤ} {a d : ℂ}
  {F G : CylinderOp.Space} {f g : ℝ → ℂ} {u v : Wave} {p : Slot} {J : Finset ℤ}
  {l : ℕ} {𝓜 : Fin l → Cylinder} {φ ψ : Slot → ℝ} {V W : Fin l → Slot → ℝ}
  {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {A : X × ℝ → ℂ} {q : X}
open PacketLift
variable {ν : Normal} {j : Fin l}
open Azimuthal
open PacketMass (μ Total point)
variable {r : ℝ} {d₁ d₂ : ℝ × ℝ} {k : ℕ}

lemma fiber_sum (hf : Waveform M h φ) (p : ℝ × ℝ) :
    HasSum (fun m => sqFn (series φ m) p) (fiber φ p) := by
  let f : ℝ → ℂ := fun t => (φ (p.1,p.2,t):ℂ)
  have hc : Continuous f := (line (smooth_cast hf) p.1 p.2).continuous
  have hl : MemLp f 2 (volume.restrict (Ioc 0 period)) :=
    (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr
      ((hc.norm.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
  have he := hasSum_sq_fourierCoeffOn positive hl
  simp only [← Azimuthal.coeff_eq,sub_zero,smul_eq_mul,intervalIntegral.integral_of_le positive.le,
    ← integral_Ico_eq_integral_Ioc,f,Complex.norm_real,Real.norm_eq_abs,sq_abs] at he
  exact he

lemma total (hf : Waveform M h φ) :
    HasSum (fun m => Meridian.mass (series φ m)) (∫ p, fiber φ p ∂meridianMeasure) := by
  let D := fun m => sqFn (series φ m)
  refine hasSum_integral_of_dominated_convergence (F := D) D
    (fun m => (Meridian.sq_int (Meridian.mem (rapid hf m))).aestronglyMeasurable)
    (fun m => Eventually.of_forall fun p => (Real.norm_of_nonneg (sq_nonnegative _ _)).le)
    (Eventually.of_forall fun p => (fiber_sum hf p).summable) ?_
    (Eventually.of_forall (fiber_sum hf))
  exact (fiber_int hf).congr (Eventually.of_forall fun p => (fiber_sum hf p).tsum_eq.symm)

lemma diagonal (hu : rapidWave u) : (bracket u u).re = period⁻¹ * Meridian.mass u := by
  have he (p : ℝ × ℝ) : Function.uncurry (Meridian.prod u u) p = (sqFn u p:ℂ) :=
    Strip.sesq_diag _
  rw [integral_pair (Meridian.mem hu) (Meridian.mem hu)]
  simp_rw [he]
  rw [integral_complex_ofReal,← Complex.ofReal_div,Complex.ofReal_re,div_eq_inv_mul]
  rfl

lemma normalized (hf : Waveform M h φ) :
    ChartMeasure.mean (φ * φ) = period⁻¹ * ∫ p, fiber φ p ∂meridianMeasure := by
  rw [PacketMass.mean_eq (prod_int hf hf),integral_prod (fun x : Total => (φ * φ) (point x)) (prod_int hf hf)]
  simp only [point,Pi.mul_apply,fiber,sq,integral_const_mul]
  ring

theorem parseval (hf : Waveform M h φ) :
    HasSum (fun m => (bracket (series φ m) (series φ m)).re) (ChartMeasure.mean (φ * φ)) := by
  simp_rw [diagonal (rapid hf _),normalized hf]
  exact (total hf).mul_left _

end Corner.AngularMass
