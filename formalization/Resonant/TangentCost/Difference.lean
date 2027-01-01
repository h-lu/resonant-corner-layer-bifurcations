module
public import Resonant.TangentCost.Lower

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

def high (d : Data N) (K : ℝ) :=
  2 * ((K^2+K)^2 * K + (K^2 * d.r₀ + 1)^2 * K) + K

include H
lemma delta (hu : ClassicalField d u) (hr : r ∈ window d) :
    ‖actual d h y u r - field d h y u r‖ ≤ K^2 * |r| * ‖field d h y u r‖ := by
  rw [actual,field,← smul_sub,norm_smul,norm_smul,norm_sub_rev]
  refine (mul_le_mul_of_nonneg_left (delta_bound H.geom H.metric H.base hu hr)
    (norm_nonneg _)).trans ?_
  have hk := H.metric.pos
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (reverse_bound H.geom H.metric H.base hu hr)
      (by positivity)) (norm_nonneg _)).trans_eq ?_
  ring

lemma pointwise (hu : ClassicalField d u) (hp : Parts v d χ h y e u b 0)
    (hr : r ∈ window d) :
    ‖(actual d h y u - frame v d χ h y e) r‖ ≤
      ((K^2+K)*‖e‖) * (|r| * |shape v d χ h y r|) +
      ((K^2 * d.r₀+1)*|h*b|) * ‖left v d χ h y r‖ := by
  let S := shape v d χ h y r
  let L := left v d χ h y r
  have hk := H.metric.pos
  have hf : field d h y u r = S • e + (h*b) • L := by
    rw [hp r hr,Pi.zero_apply,zero_add]
  have ht : ‖field d h y u r‖ ≤ |S| * ‖e‖ + |h*b| * ‖L‖ := by
    rw [hf]
    simpa only [norm_smul,Real.norm_eq_abs] using norm_add_le (S • e) ((h*b) • L)
  have hg : field d h y u r - frame v d χ h y e r =
      (h*b) • L - S • (r • bend d y e) := by
    rw [hf,frame,smul_add,add_sub_add_left_eq_sub]
  have he : ‖field d h y u r - frame v d χ h y e r‖ ≤
      |h*b| * ‖L‖ + |S| * (|r| * (K*‖e‖)) := by
    rw [hg]
    refine (norm_sub_le ..).trans ?_
    simp only [norm_smul,Real.norm_eq_abs]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (bend_le H e) (abs_nonneg _)) (abs_nonneg _))
  have hb := (delta H hu hr).trans (mul_le_mul_of_nonneg_left ht (by positivity))
  refine (norm_sub_le_norm_sub_add_norm_sub _ (field d h y u r) _).trans
    ((add_le_add hb he).trans ?_)
  have h₀ := mul_le_mul_of_nonneg_right (abs_le.mpr hr)
    (show 0 ≤ K^2 * |h*b| * ‖L‖ by positivity)
  change _ ≤ ((K^2+K)*‖e‖) * (|r| * |S|) + ((K^2 * d.r₀+1)*|h*b|) * ‖L‖
  linarith only [h₀]

lemma diff (hu : ClassicalField d u) (hp : Parts v d χ h y e u b 0) :
    size d (actual d h y u - frame v d χ h y e) ≤
      2 * (((K^2+K)*‖e‖)^2 * (K*h^2) + ((K^2*d.r₀+1)*|h*b|)^2 * K) := by
  have hs : Sized d (fun r => |r| * |shape v d χ h y r|) (K*h^2) := by
    refine ⟨continuous_abs.continuousOn.mul (shape_cont H.cal H.cut).abs.continuousOn,?_⟩
    simpa only [mul_pow,sq_abs] using H.second
  have hg := (hs.scale ((K^2+K)*‖e‖)).add (H.leftB.scale ((K^2*d.r₀+1)*|h*b|))
  have ht := ((actual_cont H.geom H.base hu h).sub (frame_cont H e)).norm
  refine (hg.dom ht ?_).bound
  intro r hr
  rw [abs_of_nonneg (norm_nonneg _)]
  exact (pointwise H hu hp hr).trans (le_abs_self _)

lemma upper (hu : ClassicalField d u) (hp : Parts v d χ h y e u b 0) :
    size d (actual d h y u) ≤ ‖e‖^2 + high d K*h^2*(‖e‖^2 + b^2) := by
  have hi := (abs_le.mp (tilt_error H b e)).2
  have hj := mul_le_mul_of_nonneg_right H.amount_hi (sq_nonneg ‖e‖)
  have hk := H.metric.pos
  have he := diff H hu hp
  rw [mul_pow _ |h*b|,sq_abs] at he
  have hn : 0 ≤ (∫ r in window d, r^2 * shape v d χ h y r ^ 2) * ‖bend d y e‖^2 :=
    mul_nonneg (integral_nonneg fun _ => by positivity) (sq_nonneg _)
  have hz : 0 ≤ 2*(K^2+K)^2*K*h^2*b^2 + 2*(K^2*d.r₀+1)^2*K*h^2*‖e‖^2 := by positivity
  rw [balance H hu (show ContinuousOn (0 : ℝ → E N) (window d) from continuousOn_const) hp,show mixed v d χ h y e 0 = 0 by simp [mixed]]
  unfold high
  linarith only [hi,hj,he,hn,hz]

end Corner.TangentCost
