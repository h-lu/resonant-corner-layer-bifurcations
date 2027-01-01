module
public import Resonant.Azimuthal.Mean
import TauCeti.Analysis.Calculus.IteratedFDeriv.Prod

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

abbrev Interval := Icc (0:ℝ) period

local instance : MeasureSpace Interval := Measure.Subtype.measureSpace

lemma one_int : Integrable (fun _ : Interval => (1:ℝ)) volume :=
  (integrableOn_iff_comap_subtypeVal measurableSet_Icc).mp
    (show IntegrableOn (fun _ : ℝ => (1:ℝ)) Interval volume from continuous_const.integrableOn_Icc)

def weighted (m : ℤ) (A : X × ℝ → ℂ) (p : X × ℝ) :=
  (period:ℂ)⁻¹ * star (harm m p.2) * A p

lemma regular (ha : ContDiff ℝ ∞ A) (m : ℤ) : ContDiff ℝ ∞ (weighted m A) :=
  (contDiff_const.mul (Complex.conjCLE.toContinuousLinearMap.contDiff.comp ((harm_smooth m).comp contDiff_snd))).mul ha

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
lemma formula (A : X × ℝ → ℂ) (m : ℤ) (x : X) :
    coeff m (fun t => A (x,t)) = ∫ t : Interval, (1:ℝ) • weighted m A (x,t) := by
  simp only [coeff,← integral_const_mul,← mul_assoc,← integral_Icc_eq_integral_Ico,
    ← integral_subtype measurableSet_Icc,one_smul,weighted]

lemma avg (ha : ContDiff ℝ ∞ A) (m : ℤ) :
    ContDiff ℝ ∞ (fun x => coeff m (fun t => A (x,t))) := by
  simp_rw [formula]
  exact contDiffOn_univ.mp (TauCeti.contDiffOn_integral_smul_of_contDiffOn (n := ⊤)
    one_int continuous_subtype_val isOpen_univ (regular ha m).contDiffOn
      (fun _ _ _ => mem_univ _))

lemma avg_deriv {D : ℝ × ℝ → ℂ} (ha : ContDiff ℝ ∞ D) (m : ℤ) (x : ℝ) :
    deriv (fun r => coeff m (fun t => D (r,t))) x =
      coeff m (fun t => deriv (fun r => D (r,t)) x) := by
  have hv : ContDiffOn ℝ 1 (weighted m D) univ := (regular ha m).contDiffOn.of_le (by simp)
  have hk : ∀ y : Interval, (x,y.val) ∈ (univ : Set (ℝ × ℝ)) := fun _ => mem_univ _
  have hd := TauCeti.hasFDerivAt_integral_smul_of_contDiffOn one_int continuous_subtype_val
    isOpen_univ hv hk
  have hi := TauCeti.integrable_smul_of_continuousOn one_int continuous_subtype_val
    ((ContDiffOn.fderiv_partial_of_isOpen (m := 0) (F := weighted m D)
      (by simpa only [zero_add] using hv) isOpen_univ).continuousOn) hk
  simp_rw [formula D]
  rw [hd.hasDerivAt.deriv,ContinuousLinearMap.integral_apply hi,
    formula (fun p : ℝ × ℝ => deriv (fun r => D (r,p.2)) p.1) m x]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  have h₁ : DifferentiableAt ℝ (fun r => D (r,y)) x :=
    (ha.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) x
  simp only [one_smul]
  exact (h₁.hasDerivAt.const_mul ((period:ℂ)⁻¹ * star (harm m y))).deriv

end Corner.Azimuthal
