module
public import Resonant.RayMoment.Sizes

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

lemma square_scaled (hp : 0 < d.κ y) (hh : 0 < h)
    (χ : Line) (v : Normal) (t : ℝ) :
    width d h y * shape v d χ h y (width d h y*t) ^ 2 =
      χ (width d h y*t)^2 * v.φ t ^ 2 := by
  have hr : 0 < Zoom.root d y := (Zoom.root_laws hp).1
  have he : Zoom.root d y * (width d h y * t / h) = t := by
    unfold width
    field_simp
  have hs : (d.κ y^(1/6:ℝ))^2 = Zoom.root d y := by
    rw [← Real.rpow_mul_natCast hp.le,Zoom.root]
    norm_num
  rw [shape,fiber,show d.κ y ^ (1/3:ℝ) = Zoom.root d y from rfl,he,
    div_pow,Real.sq_sqrt hh.le,mul_pow,mul_pow,hs,width]
  field_simp

lemma scaled_amount (hp : 0 < d.κ y) (hc : Cut χ d.r₀)
    (hh : 0 < h) :
    amount v d χ h y = ∫ t, χ (width d h y*t)^2 * v.φ t ^ 2 := by
  rw [amount,rescale (show 0 < width d h y from div_pos hh (Zoom.root_laws hp).1) _ (fun _ ht => by simp [shape_off hc ht])]
  simp only [square_scaled hp hh]


lemma cutoff_lip (hc : Cutoff χ d.r₀ a) (hb : ∀ r, |deriv χ r| ≤ B) (r s : ℝ) :
    |χ r ^ 2 - χ s ^ 2| ≤ 2 * B * |r-s| := by
  have h := (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun x _ => hc.cut.2.1.differentiable (by simp) x)
    (fun x _ => show ‖deriv χ x‖ ≤ B from hb x) (mem_univ s) (mem_univ r)
  have hn : |χ r + χ s| ≤ 2 :=
    (abs_add_le _ _).trans ((add_le_add (hc.bound _) (hc.bound _)).trans_eq (by norm_num))
  rw [sq_sub_sq,abs_mul,mul_assoc]
  exact mul_le_mul hn h (abs_nonneg _) (by norm_num)

lemma inv_lip (hd : Geometry d) : ∃ L > 0, ∀ y ∈ d.surface, ∀ᶠ z in 𝓝 y,
    |(Zoom.root d z)⁻¹ - (Zoom.root d y)⁻¹| ≤ L * ‖z-y‖ := by
  let f := (Zoom.root d)⁻¹
  have h (y) (hy : y ∈ d.surface) : ContDiffAt ℝ 1 f y :=
    (((Zoom.kappa_around hd hy).self_of_nhds.2).inv (root_pos hd hy).ne').of_le (by simp)
  obtain ⟨B,hB,hb⟩ := RefBuild.compact_upper hd.surface_compact
    (p := fun y => ‖fderiv ℝ f y‖) (fun y hy =>
      ((h y hy).continuousAt_fderiv one_ne_zero).norm.continuousWithinAt)
  refine ⟨B+1,by positivity,fun y hy => ?_⟩
  have ht := (h y hy).continuousAt_fderiv one_ne_zero
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (((h y hy).eventually (by decide)).and
    (ht.norm.eventually (ge_mem_nhds ((hb y hy).trans_lt (lt_add_one B)))))
  filter_upwards [ball_mem_nhds y hr] with z hz
  exact (convex_ball y r).norm_image_sub_le_of_norm_fderiv_le
    (fun _ hx => (hs hx).1.differentiableAt one_ne_zero)
    (fun _ hx => (hs hx).2) (mem_ball_self hr) hz

lemma grad_amount (hv : Calibrated v) (hd : Geometry d) (hc : Cutoff χ d.r₀ a) :
    ∃ K > 0, ∀ h > 0, ∀ y ∈ d.surface, ‖tang d y (amount v d χ h)‖ ≤ K*h := by
  obtain ⟨L,hl,hL⟩ := inv_lip hd
  obtain ⟨B,hb,hB⟩ := cut_deriv hc.cut
  have hn := Major.coord.nonneg v
  refine ⟨2*B*L*Major.cost v (fun t => |t|)+1,by positivity,fun h hh y hy => ?_⟩
  refine (SliceForm.contract hd hy _).trans ?_
  rw [TauCeti.norm_gradient_eq_norm_fderiv]
  refine norm_fderiv_le_of_lip' ℝ (by positivity) ?_
  filter_upwards [Zoom.kappa_around hd hy,hL y hy] with z hz hz'
  have ht (t : ℝ) : |χ (width d h z*t)^2 - χ (width d h y*t)^2| ≤
      (2*B*h*(L * ‖z-y‖)) * |t| := by
    refine (cutoff_lip hc hB _ _).trans ?_
    rw [width,width,div_eq_mul_inv,div_eq_mul_inv,← sub_mul,← mul_sub,
      abs_mul,abs_mul,abs_of_pos hh,← mul_assoc,← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hz' (by positivity)) (abs_nonneg _)
  have hs := Major.coord.estimate hv ht
  simp only [sub_mul,integral_sub (cutoff_int hv hc _) (cutoff_int hv hc _)] at hs
  rw [Real.norm_eq_abs,scaled_amount hz.1 hc.cut hh,scaled_amount (hd.positive _ hy) hc.cut hh]
  linarith only [hs,mul_nonneg hh.le (norm_nonneg (z-y))]

end Corner.RayMoment
