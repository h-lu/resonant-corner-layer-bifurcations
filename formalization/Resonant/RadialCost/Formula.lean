module
public import Resonant.RadialCost.Ground

@[expose] public noncomputable section
namespace Corner.RadialCost
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 520000
open Physical Outside Compression Velocity NormalGap RayForm
open SliceForm (tang tang_inner field size dot physical flat left right)
variable {N n : ℕ} {d : Data N} {x y z e w : E N} {D : Set (E N)} {T : Collar d}
  {u ψ p q : Field N} {U : Family N} {X Y : ℝ → E N} {χ η f g F G : Line}
  {v : Normal} {W : Coeff N} {r s t a b c h C B K M A L ε δ l R : ℝ} {i j m : ℕ}
open RayMoment (Row connection)
open TangentCost (trial)
variable {P Q : ℝ} {F₀ : E N → Line}

def shift (v : Normal) (d : Data N) (D : Set (E N)) (U : Family N)
    (χ : Line) (h : ℝ) (y : E N) :=
  ∫ r in window d, defect v d D U h y r * shape v d χ h y r ^ 2

def driftCost (v : Normal) (d : Data N) (χ : Line) (h : ℝ) (y : E N) :=
  ∫ r in window d, pressure d χ y r * bare v d h y r ^ 2

def diagonal (v : Normal) (d : Data N) (U : Family N) (χ : Line) (h : ℝ) (y : E N) :=
  ∫ r in window d, form d U h 0 y (kernel v d χ h y) (kernel v d χ h y) r

lemma defect_cont (hv : Calibrated v) (hl : Label d D) (hu : Counting.Lower d U c C h)
    (hy : y ∈ d.surface) : ContinuousOn (defect v d D U h y) (window d) :=
  (radial_cont hu.geom hy hu.potential).sub
    (continuousOn_const.mul (W_cont hv hu.geom hl hy h).continuousOn)

lemma formula (hv : Calibrated v) (hl : Label d D) (hu : Counting.Lower d U c C h)
    (hy : y ∈ D) (hc : Cut χ d.r₀) :
    diagonal v d U χ h y = h^2 * driftCost v d χ h y + shift v d D U χ h y -
      alpha v d y * amount v d χ h y := by
  have hd := hu.geom
  have hs := hl.1 hy
  have hi := win_int (local_drift hd hs hc (smooth_base hv hd hs h) h).slope
  have hj := win_int ((cont hd hs hc).mul ((bare_cont hv hd hs h).continuousOn.pow 2))
  have ht := (shape_cont (h := h) (y := y) hv hc).continuousOn (s := window d)
  have hk := win_int ((defect_cont hv hl hu hs).mul (ht.pow 2))
  have ha := (win_int (ht.pow 2)).const_mul (alpha v d y)
  have he := (hi.add (hj.const_mul (h^2))).add hk
  conv_rhs =>
    lhs; lhs
    rw [← zero_add (h^2 * _),← drift_zero hd hs hc (smooth_base hv hd hs h) h]
  erw [driftCost,shift,amount,← integral_const_mul,← integral_const_mul,
    ← integral_add hi (hj.const_mul (h^2)),← integral_add (hi.add (hj.const_mul (h^2))) hk,
    ← integral_sub he ha]
  refine setIntegral_congr_fun measurableSet_Icc fun r hr => ?_
  simpa only [Pi.add_apply,Pi.mul_apply,Pi.pow_apply,add_zero] using identity hv hd hl hy hc hu.pos hr U 0

lemma drift_cost (hv : Calibrated v) (hd : Geometry d) (hc : Cutoff χ d.r₀ a) :
    ∃ K > 0, ∀ h > 0, ∀ y ∈ d.surface, |driftCost v d χ h y| ≤ K := by
  obtain ⟨K,hK,hk⟩ := bound hd hc
  refine ⟨K,hK,fun h hh y hy => ?_⟩
  have hs := RayForm.base hv hd hy hh
  have hi : IntegrableOn (fun r => bare v d h y r ^ 2) (window d) := win_int (hs.cont.pow 2)
  have he := mul_le_mul_of_nonneg_left hs.bound hK.le
  rw [mul_one] at he
  refine le_trans ?_ he
  rw [driftCost,← Real.norm_eq_abs,← integral_const_mul]
  refine norm_integral_le_of_norm_le (hi.const_mul K) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg (bare v d h y r))]
  exact mul_le_mul_of_nonneg_right (hk _ hy _ hr) (sq_nonneg _)

end Corner.RadialCost
