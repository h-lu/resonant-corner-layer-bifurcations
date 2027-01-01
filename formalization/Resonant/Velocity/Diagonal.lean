module
public import Resonant.Velocity.Pointwise
public import Resonant.Passage.Mass

@[expose] public noncomputable section
namespace Corner.Velocity
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 450000
open Physical Outside
variable {N : ℕ} {d : Data N} {x y z : E N} {r s t h a b : ℝ}
  {S D K : Set (E N)} {T : Collar d} {ψ f g u w : Field N} {χ η : Line} {v : Normal}
  {I : Set ℝ}
open Compression
variable {U : Family N} {W : Coeff N} {p q c C M A B L : ℝ} {F G : Line}
open Virial Counting
variable {l : ℝ}
def diagonal (v : Normal) (d : Data N) (χ : Line) (h : ℝ) (f g : Field N) (y : E N) :=
  average v d χ h y (fun r => g (d.atR y r)) * f y ^ 2

lemma diagonal_eq (hv : Calibrated v) (hd : Geometry d) (T : Collar d) (hD : Label d D)
    (hc : Cut χ d.r₀) (hh : 0 < h) (hf : ∀ y ∈ D, ContDiffAt ℝ 2 f y)
    (hg : ContinuousOn g d.closed) :
    IntegrableOn (diagonal v d χ h f g) D (area N) ∧
    (∫ x in d.Ω, g x * Compression.lift T D (atom v d χ h) f x ^ 2) =
      ∫ y in D, diagonal v d χ h f g y ∂area N := by
  let u := Compression.lift T D (atom v d χ h) f
  let H := fun x => g x * u x ^ 2
  have hu : ClassicalField d u := lift_classical hv hd T hD hc hh hf
  have hr : ContinuousOn H (d.tube D (window d)) :=
    (hg.mul ((cont hu).pow 2)).mono ((inside hd hD).trans subset_closure)
  have hK := Locality.label_compact hd hD
  have hi := Tube.integrable_prod_on (I := window d) hd hK hD.1 isCompact_Icc
    (Tube.weighted_cont hd hD.1 hr)
  have he (y) (hy : y ∈ D) : (∫ t in window d, Tube.weighted d H (y,t)) =
      diagonal v d χ h f g y := by
    rw [diagonal,average,← integral_mul_const]
    apply setIntegral_congr_fun measurableSet_Icc
    intro t ht
    dsimp only [Tube.weighted,H,u]
    rw [lift_at T hD hy ht]
    ring
  refine ⟨hi.integral_prod_left.congr ?_,?_⟩
  · filter_upwards [ae_restrict_mem hK.measurableSet] with y hy
    exact he y hy
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hd.isOpen.measurableSet
    (inside hd hD) (fun x hx => by simp [lift_out T hx.2])]
  exact (Tube.integral (I := window d) hd T hK hD.1 isCompact_Icc
    (fun _ ht => short T ht) hr).trans (setIntegral_congr_fun hK.measurableSet he)

lemma surface_int (hd : Geometry d) (hD : Label d D) (hf : ContinuousOn f D) :
    IntegrableOn f D (area N) := by
  have hK := Locality.label_compact hd hD
  exact hf.integrableOn_of_subset_isCompact hK hK.measurableSet Subset.rfl
    ((measure_mono hD.1).trans_lt (Tube.area_finite hd)).ne

lemma average_test (hd : Geometry d) (hD : Label d D) (hf : ContinuousOn f D)
    (hm : surfacePair D f f ≤ 1) (hL : 0 ≤ L) (hg : ∀ y ∈ D, |g y| ≤ L) :
    |∫ y in D, g y * f y ^ 2 ∂area N| ≤ L := by
  have hi := surface_int hd hD (hf.pow 2)
  rw [← Real.norm_eq_abs]
  refine le_trans (norm_integral_le_of_norm_le (hi.const_mul L) ?_) ?_
  · filter_upwards [ae_restrict_mem (Locality.label_compact hd hD).measurableSet] with y hy
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg (f y))]
    exact mul_le_mul_of_nonneg_right (hg y hy) (sq_nonneg _)
  rw [integral_const_mul]
  exact mul_le_of_le_one_right hL (by simpa only [sq,surfacePair,Pi.mul_apply] using hm)

lemma compressed_cont (hv : Calibrated v) (hd : Geometry d) (hD : Label d D)
    (hc : Cut χ d.r₀) (hh : 0 < h) (hψ : ClassicalField d ψ) :
    ContinuousOn (compressed v d χ h ψ) D :=
  fun _ hy => (compressed_reg hv hd hc (hD.1 hy) hh hψ).continuousAt.continuousWithinAt


end Corner.Velocity
