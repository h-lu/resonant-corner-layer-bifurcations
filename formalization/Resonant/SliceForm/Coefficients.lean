module
public import Resonant.SliceForm.Scale

@[expose] public noncomputable section
namespace Corner.SliceForm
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
open RayForm
variable {z e ξ ζ : E N} {p m b₀ : Field N} {F G : E N → Line}

lemma half_bound (hd : Geometry d) (hy : y ∈ d.surface) (hb : JacBound d B)
    (hr : r ∈ window d) :
    ‖tang d y (fun z => halfJac d z r)‖ ≤ B * halfJac d y r := by
  refine (contract hd hy _).trans ?_
  rw [TauCeti.norm_gradient_eq_norm_fderiv]
  have hf := ((joint_reg hd hy hr).differentiableAt (by decide)).hasFDerivAt.comp (f := fun z => (z,r)) y
    ((hasFDerivAt_id (𝕜 := ℝ) y).prodMk (hasFDerivAt_const r y))
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hb.pos.le (half_pos hd hy hr).le) ?_
  intro e
  have he : fderiv ℝ (fun z => halfJac d z r) y e = fderiv ℝ (joint d) (y,r) (e,0) :=
    DFunLike.congr_fun hf.fderiv e
  rw [he]
  refine ((fderiv ℝ (joint d) (y,r)).le_opNorm (e,0)).trans ?_
  rw [Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _)]
  exact mul_le_mul_of_nonneg_right (hb.bound _ hy _ hr) (norm_nonneg _)

def correction (v : Normal) (d : Data N) (χ : Line) (h : ℝ) (y : E N) (r : ℝ) :=
  kernel v d χ h y r • tang d y (fun z => halfJac d z r)

lemma correction_bound (hd : Geometry d) (hy : y ∈ d.surface) (hb : JacBound d B)
    (hr : r ∈ window d) :
    ‖correction v d χ h y r‖ ≤ B * |shape v d χ h y r| := by
  rw [correction,norm_smul,Real.norm_eq_abs,kernel,abs_div,abs_of_pos (half_pos hd hy hr)]
  refine (mul_le_mul_of_nonneg_left (half_bound hd hy hb hr)
    (div_nonneg (abs_nonneg _) (half_pos hd hy hr).le)).trans_eq ?_
  have hp := (half_pos hd hy hr).ne'
  field_simp

lemma decompose_left (hv : Calibrated v) (hd : Geometry d) (hy : y ∈ d.surface)
    (hc : Cut χ d.r₀) (hr : r ∈ window d) :
    left v d χ h y r = tang d y (fun z => shape v d χ h z r) - correction v d χ h y r := by
  have hk := (along_kernel hv hd hy hc h).diff hr
  have hj := (along_half hd hy).diff hr
  have he := tang_congr hd hy (hj.mul hk) ((along_shape hv hd hy hc h).diff hr)
    (Eventually.of_forall fun z hz => by
      rw [Pi.mul_apply,kernel,mul_div_cancel₀ _ (half_pos hd hz hr).ne'])
  rw [tang_mul d hj hk] at he
  exact eq_sub_of_add_eq he

lemma decompose_right (hv : Calibrated v) (hd : Geometry d) (hy : y ∈ d.surface)
    (hc : Cut χ d.r₀) (hr : r ∈ window d) :
    right v d χ h y r = tang d y (fun z => shape v d χ h z r) + correction v d χ h y r := by
  have he := tang_mul d ((along_half hd hy).diff hr) ((along_shape hv hd hy hc h).diff hr)
  simp only [Pi.mul_def] at he
  unfold right correction kernel
  simp_rw [mul_comm (shape v d χ h _ r)]
  rw [he,smul_add,inv_smul_smul₀ (half_pos hd hy hr).ne',smul_smul,div_eq_inv_mul]



lemma both (hv : Calibrated v) (hd : Geometry d) (hc : Cutoff χ d.r₀ a) :
    ∃ K > 0, ∀ h > 0, ∀ y ∈ d.surface,
      Sized d (fun r => ‖left v d χ h y r‖) K ∧ Sized d (fun r => ‖right v d χ h y r‖) K := by
  obtain ⟨B,hb,hu⟩ := rate hd
  obtain ⟨C,hj⟩ := jac_bound hd
  have ht : 0 ≤ total (generator v) := integral_nonneg fun _ => sq_nonneg _
  have hp := hj.pos
  refine ⟨2*(B^2 * total (generator v) + C^2 * 1),by positivity,?_⟩
  intro h hh y hy
  have hshape := shape_bound hv hd hy hc hh
  have habs : Sized d (fun r => |shape v d χ h y r|) 1 :=
    hshape.dom hshape.cont.abs (fun _ _ => (abs_abs _).le)
  have he := (shape_cost hv hd hy hc hh hb (hu _ hy)).add (habs.scale C)
  constructor
  · apply he.dom (left_cont hv hd hy hc.cut).norm
    intro r hr
    rw [abs_norm,decompose_left hv hd hy hc.cut hr]
    exact (norm_sub_le ..).trans ((add_le_add le_rfl (correction_bound hd hy hj hr)).trans
      (le_abs_self _))
  · apply he.dom (right_cont hv hd hy hc.cut).norm
    intro r hr
    rw [abs_norm,decompose_right hv hd hy hc.cut hr]
    exact (norm_add_le ..).trans ((add_le_add le_rfl (correction_bound hd hy hj hr)).trans
      (le_abs_self _))


end Corner.SliceForm
