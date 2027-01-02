module
public import Resonant.Tube.Integral
public import Resonant.Reference.Gate
public import Resonant.Dilation

@[expose] public noncomputable section
namespace Corner.Compression
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 450000
open Physical Outside
variable {N : ℕ} {d : Data N} {x y z : E N} {r s t h a b : ℝ}
  {S D K : Set (E N)} {T : Collar d} {ψ f g u w : Field N} {χ η : Line} {v : Normal}
  {I : Set ℝ}
def window (d : Data N) := Icc (-d.r₀) d.r₀

def shape (v : Normal) (d : Data N) (χ : Line) (h : ℝ) (y : E N) (t : ℝ) :=
  χ t * fiber v d y (t/h) / Real.sqrt h

def amount (v : Normal) (d : Data N) (χ : Line) (h : ℝ) (y : E N) :=
  ∫ t in window d, shape v d χ h y t ^ 2

def coeff (v : Normal) (d : Data N) (χ : Line) (h : ℝ) (ψ : Field N) (y : E N) :=
  ∫ t in window d, shape v d χ h y t * Real.sqrt (jac d y t) * ψ (d.atR y t)

lemma short (T : Collar d) (ht : t ∈ window d) : |t| < T.R :=
  (abs_le.mpr ht).trans_lt T.radius

lemma rescale (hh : 0 < h) (F : Line) (ho : ∀ t ∉ window d, F t = 0) :
    ∫ t in window d, F t = ∫ s, h * F (h*s) := by
  rw [Dilation.integral hh,setIntegral_eq_integral_of_forall_compl_eq_zero ho]

lemma shape_off (hc : Cut χ d.r₀) (ht : t ∉ window d) :
    shape v d χ h y t = 0 := by
  have he := RefBuild.cut_off hc (le_of_not_gt (fun hs => ht (abs_le.mp hs.le)))
  simp [shape,he]

lemma amount_eq (hc : Cut χ d.r₀) (hh : 0 < h) :
    amount v d χ h y = ∫ s, (χ (h*s) * fiber v d y s)^2 := by
  rw [amount,rescale hh _ (fun _ ht => by rw [shape_off hc ht,zero_pow (by decide : 2 ≠ 0)])]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  dsimp only [shape]
  rw [mul_div_cancel_left₀ _ hh.ne',div_pow,Real.sq_sqrt hh.le,
    mul_div_cancel₀ _ hh.ne']

lemma coeff_eq (hc : Cut χ d.r₀) (hh : 0 < h) :
    coeff v d χ h ψ y =
      ∫ s, χ (h*s) * fiber v d y s * Real.sqrt (h * jac d y (h*s)) * ψ (d.atR y (h*s)) := by
  rw [coeff,rescale hh _ (fun _ ht => by simp [shape_off hc ht])]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  dsimp only [shape]
  rw [mul_div_cancel_left₀ _ hh.ne',Real.sqrt_mul hh.le]
  have hp := Real.sqrt_pos.mpr hh
  field_simp
  rw [Real.sq_sqrt hh.le]
  ring

lemma compressed_eq (hc : Cut χ d.r₀) (hh : 0 < h) :
    compressed v d χ h ψ y = coeff v d χ h ψ y / Real.sqrt (amount v d χ h y) := by
  rw [amount_eq hc hh,coeff_eq hc hh]
  rfl



lemma shape_cont (hv : Calibrated v) (hc : Cut χ d.r₀) :
    Continuous (shape v d χ h y) := by
  unfold shape fiber
  exact (hc.2.1.continuous.mul (continuous_const.mul
    (hv.smooth.continuous.comp (continuous_const.mul (continuous_id.div_const _))))).div_const _

lemma amount_pos (hv : Calibrated v) (hd : Geometry d) (hc : Cut χ d.r₀)
    (hh : 0 < h) (hy : y ∈ d.surface) : 0 < amount v d χ h y := by
  have hs : HasCompactSupport (fun t => shape v d χ h y t ^ 2) :=
    HasCompactSupport.intro (K := window d) isCompact_Icc (fun _ ht => by simp [shape_off hc (d := d) ht])
  have he : shape v d χ h y 0 ≠ 0 := by
    rw [shape,hc.2.2.1.self_of_nhds,fiber]
    have hp := hd.positive _ hy
    have hf : ∀ s, 0 < v.φ s := hv.2.2.2.2.2.2.2
    exact (div_pos (mul_pos one_pos (mul_pos (Real.rpow_pos_of_pos hp _) (hf _)))
      (Real.sqrt_pos.mpr hh)).ne'
  rw [amount,setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun _ ht => by simp [shape_off hc ht])]
  exact ((shape_cont hv hc).pow 2).integral_pos_of_hasCompactSupport_nonneg_ne_zero
    hs (fun _ => sq_nonneg _) (pow_ne_zero 2 he)


end Corner.Compression
