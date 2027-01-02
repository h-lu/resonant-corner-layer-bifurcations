module
public import Resonant.RayForm.Coefficients

@[expose] public noncomputable section
namespace Corner.RayForm
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 470000
variable {V f g w φ : Line} {v : Normal} {r s t a b c h q M L R δ ε γ : ℝ}
  {n : ℕ} {j : LineJet}
open Physical Outside Compression Velocity
variable {N : ℕ} {d : Data N} {D : Set (E N)} {x y : E N} {T : Collar d}
  {u ψ : Field N} {U : Family N} {χ η : Line} {B C A c₀ l : ℝ}
variable {ρ : ℝ} {k : Line}
open NormalGap
variable {W : Coeff N} {P Q : Line} {K H : ℝ}
def kernel (v : Normal) (d : Data N) (χ : Line) (h : ℝ) (y : E N) (r : ℝ) :=
  shape v d χ h y r / halfJac d y r

def flux (v : Normal) (d : Data N) (χ : Line) (h : ℝ) (y : E N) (f : Line) (r : ℝ) :=
  h^2 * deriv (shape v d χ h y) r * (halfJac d y r * f r)

lemma kernel_local (hv : Calibrated v) (hd : Geometry d) (hy : y ∈ d.surface)
    (hc : Cut χ d.r₀) (h : ℝ) : Local d (kernel v d χ h y) := by
  intro t ht
  exact ((shape_smooth hv hd hy hc h).contDiffAt.of_le (by simp)).div
    ((half_reg hd hy ht).of_le (by decide)) (half_pos hd hy ht).ne'

lemma flux_local (hv : Calibrated v) (hd : Geometry d) (hy : y ∈ d.surface)
    (hc : Cut χ d.r₀) (hf : Local d f) (h : ℝ) : Local d (flux v d χ h y f) := by
  have hs := (contDiff_infty_iff_deriv.mp (shape_smooth hv hd hy hc h)).2
  intro t ht
  exact (contDiffAt_const.mul (hs.contDiffAt.of_le (by simp))).mul
    (((half_reg hd hy ht).of_le (by decide)).mul (hf _ ht))

lemma flux_zero (hc : Cut χ d.r₀) (hr : r ∉ Ioo (-d.r₀) d.r₀) :
    flux v d χ h y f r = 0 := by
  have hs : shape v d χ h y =ᶠ[𝓝 r] 0 := by
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp
      (show r ∉ tsupport χ from fun he => hr (hc.2.2.2 he))] with t ht
    simp [shape,ht]
  simp [flux,hs.deriv_eq]

lemma flux_integral (hv : Calibrated v) (hd : Geometry d) (hy : y ∈ d.surface)
    (hc : Cut χ d.r₀) (hf : Local d f) (h : ℝ) :
    (∫ r in window d, deriv (flux v d χ h y f) r) = 0 := by
  have ha := neg_le_self hc.1.le
  have hl := flux_local hv hd hy hc hf h
  have hd' : ∀ t ∈ uIcc (-d.r₀) d.r₀,
      HasDerivAt (flux v d χ h y f) (deriv (flux v d χ h y f) t) t := by
    rw [uIcc_of_le ha]
    exact fun t ht => ((hl _ ht).differentiableAt one_ne_zero).hasDerivAt
  have hi : IntervalIntegrable (deriv (flux v d χ h y f)) volume (-d.r₀) d.r₀ := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ha]
    exact hl.slope
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd' hi
  rw [intervalIntegral.integral_of_le ha,← integral_Icc_eq_integral_Ioc,flux_zero hc (by simp),
    flux_zero hc (by simp),sub_zero] at he
  exact he


end Corner.RayForm
