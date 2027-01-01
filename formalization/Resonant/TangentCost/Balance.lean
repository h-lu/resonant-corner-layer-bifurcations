module
public import Resonant.TangentCost.Frame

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

def mixed (v : Normal) (d : Data N) (χ : Line) (h : ℝ) (y e : E N) (Y : ℝ → E N) :=
  ∫ r in window d, shape v d χ h y r * ⟪e,Y r⟫

def Parts (v : Normal) (d : Data N) (χ : Line) (h : ℝ) (y e : E N) (u : Field N)
    (b : ℝ) (Y : ℝ → E N) :=
  ∀ r ∈ window d, field d h y u r = Y r + shape v d χ h y r • e +
    (h*b) • left v d χ h y r

include H
lemma match_at (hu : ClassicalField d u) (hr : r ∈ window d) (e : E N) :
    ⟪frame v d χ h y e r,actual d h y u r⟫ =
      shape v d χ h y r * ⟪e,field d h y u r⟫ := by
  have he := SliceForm.delta_inner H.geom H.base hu hr e
  rw [inner_sub_left] at he
  rw [frame,actual,field,real_inner_smul_left,real_inner_smul_right,real_inner_smul_right,
    real_inner_comm (flat ..) e,real_inner_comm (physical ..) _,inner_add_right,
    real_inner_smul_right,bend,← he]
  ring

lemma duality (hu : ClassicalField d u) (hY : ContinuousOn Y (window d))
    (hp : Parts v d χ h y e u b Y) :
    dot d (frame v d χ h y e) (actual d h y u) =
      mixed v d χ h y e Y + amount v d χ h y * ‖e‖^2 + h*b * tilt v d χ h y e := by
  have hs := (shape_cont (h := h) (y := y) H.cal H.cut).continuousOn (s := window d)
  have he := continuousOn_const (c := e) (s := window d)
  have hi := win_int (hs.mul (he.inner (𝕜 := ℝ) hY))
  have hj := (win_int (hs.pow 2)).mul_const (‖e‖^2)
  have hk := (win_int (hs.mul (he.inner (𝕜 := ℝ)
    (left_cont (h := h) H.cal H.geom H.base H.cut)))).const_mul (h*b)
  erw [mixed,amount,tilt,← integral_mul_const,← integral_const_mul,← integral_add hi hj,
    ← integral_add (hi.add hj) hk]
  apply setIntegral_congr_fun measurableSet_Icc
  intro r hr
  simp only [match_at H hu hr,hp r hr,inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
    Pi.add_apply,Pi.mul_apply,Pi.pow_apply]
  ring

lemma balance (hu : ClassicalField d u) (hY : ContinuousOn Y (window d))
    (hp : Parts v d χ h y e u b Y) :
    size d (actual d h y u) = amount v d χ h y * ‖e‖^2 + 2 * mixed v d χ h y e Y +
      2 * h*b * tilt v d χ h y e -
      (∫ r in window d, r^2 * shape v d χ h y r ^ 2) * ‖bend d y e‖^2 +
        size d (actual d h y u - frame v d χ h y e) := by
  rw [complete_square (frame_cont H e) (actual_cont H.geom H.base hu h),duality H hu hY hp,
    frame_size H]
  ring

lemma tilt_error (b : ℝ) (e : E N) :
    |2 * h*b * tilt v d χ h y e| ≤ K*h^2*(‖e‖^2 + b^2) := by
  have hk := H.metric.pos
  have hh := H.small
  rw [abs_mul,abs_mul,abs_mul,abs_of_pos hh,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  refine (mul_le_mul_of_nonneg_left (H.cost e) (by positivity)).trans ?_
  have ht := mul_nonneg (show 0 ≤ K*h^2 by positivity) (sq_nonneg (‖e‖-|b|))
  rw [sub_sq,sq_abs] at ht
  linarith only [ht]

lemma bend_error (e : E N) :
    (∫ r in window d, r^2 * shape v d χ h y r ^ 2) * ‖bend d y e‖^2 ≤
      K^3 * h^2 * ‖e‖^2 := by
  have hk := H.metric.pos
  exact (mul_le_mul H.second (pow_le_pow_left₀ (norm_nonneg _) (bend_le H e) 2)
    (sq_nonneg _) (by positivity)).trans_eq (by ring)

end Corner.TangentCost
