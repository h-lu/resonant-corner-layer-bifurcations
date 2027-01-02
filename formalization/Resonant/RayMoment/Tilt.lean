module
public import Resonant.RayMoment.Jacobi

@[expose] public noncomputable section
namespace Corner.RayMoment
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 520000
open Physical Outside Compression Velocity NormalGap RayForm
open SliceForm (tang tang_inner field size dot physical flat left right)
variable {N n : ℕ} {d : Data N} {x y z e w : E N} {D : Set (E N)} {T : Collar d}
  {u ψ p q : Field N} {U : Family N} {X Y : ℝ → E N} {χ η f g F G : Line}
  {v : Normal} {W : Coeff N} {r s t a b c h C B K M A L ε δ l R : ℝ} {i j m : ℕ}

open SliceForm (correction along_shape along_half left_cont decompose_left)

lemma differentiate (hv : Calibrated v) (hd : Geometry d) (hy : y ∈ d.surface)
    (hc : Cut χ d.r₀) (h : ℝ) (e : E N) :
    (∫ r in window d, shape v d χ h y r *
      ⟪e,tang d y (fun z => shape v d χ h z r)⟫) =
      ⟪tang d y (amount v d χ h),e⟫ / 2 := by
  have hf := along_shape hv hd hy hc h
  have hi := (hf.prod hf).integral e
  rw [eq_div_iff (by norm_num : (2:ℝ) ≠ 0),← integral_mul_const]
  unfold amount
  simp only [sq]
  refine Eq.trans ?_ hi.symm
  refine setIntegral_congr_fun measurableSet_Icc fun r hr => ?_
  have ht := SliceForm.tang_mul d (hf.diff hr) (hf.diff hr)
  simp only [Pi.mul_def] at ht
  rw [ht,inner_add_left,real_inner_smul_left,real_inner_comm e]
  ring

lemma correction_cont (hv : Calibrated v) (hd : Geometry d) (hy : y ∈ d.surface)
    (hc : Cut χ d.r₀) (h : ℝ) :
    ContinuousOn (correction v d χ h y) (window d) :=
  ((shape_cont hv hc).continuousOn.div (half_cont _ _).continuousOn
    (fun _ hr => (half_pos hd hy hr).ne')).smul (along_half hd hy).cont

lemma correction_cost (hd : Geometry d) (hy : y ∈ d.surface) (hk : Regular d K)
    (hr : r ∈ window d) (e : E N) :
    ‖shape v d χ h y r * ⟪e,correction v d χ h y r⟫‖ ≤
      (K * ‖e‖) * (|r|^1 * shape v d χ h y r ^ 2) := by
  rw [norm_mul,Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left (norm_inner_le_norm e _) (abs_nonneg _)).trans ?_
  rw [correction,norm_smul,Real.norm_eq_abs,kernel,abs_div,abs_of_pos (half_pos hd hy hr)]
  have hp := half_pos hd hy hr
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (hk.cross _ hy _ hr) (by positivity))
      (norm_nonneg _)) (abs_nonneg _)).trans_eq ?_
  rw [pow_one,← sq_abs]
  field_simp

def tilt (v : Normal) (d : Data N) (χ : Line) (h : ℝ) (y e : E N) :=
  ∫ r in window d, shape v d χ h y r * ⟪e,left v d χ h y r⟫

lemma tilt_bound (hv : Calibrated v) (hd : Geometry d) (hc : Cutoff χ d.r₀ a)
    (hk : Regular d K) (hb : Scales d B) (hy : y ∈ d.surface) (hh : 0 < h)
    (ha : ‖tang d y (amount v d χ h)‖ ≤ A*h) (e : E N) :
    |tilt v d χ h y e| ≤
      (A/2 + K * Major.cost v (fun t => weight B t ^ 1)) * h * ‖e‖ := by
  have hp := hk.pos
  have hs := (shape_cont (y := y) (h := h) hv hc.cut).continuousOn (s := window d)
  have ht := along_shape hv hd hy hc.cut h
  have he := continuousOn_const (c := e) (s := window d)
  have hi := win_int (hs.mul (he.inner (𝕜 := ℝ) ht.cont))
  have hj := win_int (hs.mul (he.inner (𝕜 := ℝ) (correction_cont hv hd hy hc.cut h)))
  have hi' := win_int (((continuousOn_id.abs (s := window d)).pow 1).mul (hs.pow 2))
  have hm : |∫ r in window d, shape v d χ h y r * ⟪e,correction v d χ h y r⟫| ≤
      K * ‖e‖ * (h^1 * Major.cost v (fun t => weight B t ^ 1)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (moments hv hd hc hb hy hh 1) (by positivity))
    rw [← Real.norm_eq_abs,← integral_const_mul]
    exact norm_integral_le_of_norm_le (hi'.const_mul _)
      ((ae_restrict_mem measurableSet_Icc).mono fun _ hr => correction_cost hd hy hk hr e)
  have hg : tilt v d χ h y e = (∫ r in window d, shape v d χ h y r *
      ⟪e,tang d y (fun z => shape v d χ h z r)⟫) -
       ∫ r in window d, shape v d χ h y r * ⟪e,correction v d χ h y r⟫ := by
    refine Eq.trans ?_ (integral_sub hi hj)
    refine setIntegral_congr_fun measurableSet_Icc fun r hr => ?_
    simp only [decompose_left hv hd hy hc.cut hr,inner_sub_right,mul_sub]
  rw [hg,differentiate hv hd hy hc.cut]
  refine (abs_sub ..).trans ((add_le_add (b := A*h*‖e‖/2) ?_ hm).trans_eq (by ring))
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact div_le_div_of_nonneg_right
    ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ha (norm_nonneg _))) (by norm_num)

end Corner.RayMoment
