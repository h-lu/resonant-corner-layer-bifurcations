module
public import Resonant.RayMoment.Row

@[expose] public noncomputable section
namespace Corner.TangentCost
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 520000
open Physical Outside Compression Velocity NormalGap RayForm
open SliceForm (tang tang_inner field size dot physical flat left right)
variable {N n : ℕ} {d : Data N} {x y z e w : E N} {D : Set (E N)} {T : Collar d}
  {u ψ p q : Field N} {U : Family N} {X Y : ℝ → E N} {χ η f g F G : Line}
  {v : Normal} {W : Coeff N} {r s t a b c h C B K M A L ε δ l R : ℝ} {i j m : ℕ}
open RayMoment (Row tilt)
open SliceForm (val field_cont left_cont right_cont delta_bound reverse_bound)
variable (H : Row v T χ K h y)

def actual (d : Data N) (h : ℝ) (y : E N) (u : Field N) (r : ℝ) :=
  (h * halfJac d y r) • physical d y u r

def bend (d : Data N) (y e : E N) :=
  fderiv ℝ d.normal y (Corner.project d y e)

def frame (v : Normal) (d : Data N) (χ : Line) (h : ℝ) (y e : E N) (r : ℝ) :=
  shape v d χ h y r • (e + r • bend d y e)

lemma actual_sq (hd : Geometry d) (hy : y ∈ d.surface) (hr : r ∈ window d) :
    ‖actual d h y ψ r‖^2 = jac d y r * (h^2 * ‖physical d y ψ r‖^2) := by
  rw [actual,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,mul_pow,half_sq hd hy hr]
  ring

lemma actual_cont (hd : Geometry d) (hy : y ∈ d.surface) (hu : ClassicalField d u) (h : ℝ) :
    ContinuousOn (actual d h y u) (window d) := by
  have ht : ContinuousOn (fun r => gradient u (d.atR y r)) (window d) :=
    (Counting.grad hu).comp (continuous_const.add
      (continuous_id.smul continuous_const)).continuousOn
      (fun t ht => ray_mem hd hy ht)
  exact (continuous_const.mul (half_cont d y)).continuousOn.smul
    (ht.sub ((continuousOn_const.inner (𝕜 := ℝ) ht).smul continuousOn_const))

lemma complete_square (hx : ContinuousOn X (window d)) (hy : ContinuousOn Y (window d)) :
    size d Y = 2 * dot d X Y - size d X + size d (Y-X) := by
  have hi := win_int (hx.norm.pow 2)
  have hk := win_int (hx.inner (𝕜 := ℝ) hy)
  have he := win_int ((hy.sub hx).norm.pow 2)
  erw [size,size,size,dot,← integral_const_mul,← integral_sub (hk.const_mul 2) hi,
    ← integral_add ((hk.const_mul 2).sub hi) he]
  apply setIntegral_congr_fun measurableSet_Icc
  intro r _
  simp only [Pi.pow_apply,Pi.sub_apply,norm_sub_sq_real,real_inner_comm (Y r) (X r)]
  ring

include H
lemma bend_le (e : E N) : ‖bend d y e‖ ≤ K * ‖e‖ :=
  ((fderiv ℝ d.normal y).le_opNorm _).trans
    (mul_le_mul (H.metric.normal _ H.base) (SliceForm.contract H.geom H.base e)
      (norm_nonneg _) H.metric.pos.le)

lemma frame_cont (e : E N) : ContinuousOn (frame v d χ h y e) (window d) :=
  ((shape_cont H.cal H.cut).smul (continuous_const.add
    (continuous_id.smul continuous_const))).continuousOn

lemma frame_size (e : E N) :
    size d (frame v d χ h y e) =
      amount v d χ h y * ‖e‖^2 +
      (∫ r in window d, r^2 * shape v d χ h y r ^ 2) * ‖bend d y e‖^2 := by
  have hs := (shape_cont (y := y) (h := h) H.cal H.cut).continuousOn (s := window d)
  have hi := (win_int (hs.pow 2)).mul_const (‖e‖^2)
  have hj := (win_int (continuousOn_id.mul (hs.pow 2))).mul_const (2*⟪e,bend d y e⟫)
  have hk := (win_int ((continuousOn_id.pow 2).mul (hs.pow 2))).mul_const (‖bend d y e‖^2)
  conv_rhs =>
    lhs
    rw [← add_zero (_ * _),← zero_mul (2*⟪e,bend d y e⟫),← H.odd]
  erw [amount,← integral_mul_const,← integral_mul_const,← integral_mul_const,
    ← integral_add hi hj,← integral_add (hi.add hj) hk]
  apply setIntegral_congr_fun measurableSet_Icc
  intro r _
  simp only [Pi.add_apply,Pi.pow_apply,Pi.mul_apply,frame,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,norm_add_sq_real,
    real_inner_smul_right,id_eq]
  ring

end Corner.TangentCost
