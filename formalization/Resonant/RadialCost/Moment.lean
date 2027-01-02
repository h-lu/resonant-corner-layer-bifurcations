module
public import Resonant.RadialCost.Tail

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

lemma beta_eq (hd : Geometry d) (hy : y ∈ d.surface) (v : Normal) (W : Coeff N) :
    beta v d W y = ∫ t, center d W y t * v.φ t ^ 2 := by
  have hr := root_pos hd hy
  have hk := hd.positive _ hy
  have hs : (d.κ y^(1/6:ℝ))^2 = Zoom.root d y := by
    rw [← Real.rpow_mul_natCast hk.le,Zoom.root]
    norm_num
  rw [beta,← Dilation.integral (inv_pos.mpr hr),← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  rw [center,scaled,div_eq_inv_mul,fiber,show d.κ y^(1/3:ℝ) = Zoom.root d y from rfl,
    mul_inv_cancel_left₀ hr.ne',mul_pow,hs]
  field_simp

lemma center_int (hv : Calibrated v) (hd : Geometry d) (hb : Scales d B) (hy : y ∈ d.surface)
    (ho : Order v d D U W L M h) :
    Integrable (fun t => center d W y t * v.φ t ^ 2) := by
  have hl := ho.lp
  have hm := (Major.const (show 0 ≤ 2*L by positivity)).mul (major B hb.pos)
  refine (hm.int hv).mono'
    ((center_cont ho.exp hy).mul (hv.smooth.continuous.pow 2)).aestronglyMeasurable ?_
  filter_upwards with t
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg (v.φ t))]
  exact mul_le_mul_of_nonneg_right (center_le hd hb hy ho t) (sq_nonneg _)

lemma estimate (hv : Calibrated v) (hc : Cutoff χ d.r₀ a) (hb : Scales d B)
    (hl : Label d D) (hy : y ∈ D) (ho : Order v d D U W L M h)
    (hu : Virial.Control d U c C A h) (hj : Velocity.Jets d U W P h) :
    |shift v d D U χ h y - h * beta v d W y| ≤
      h^2 * Major.cost v (budget v a B C P L M) := by
  have hs := hl.1 hy
  have he := (budget_major hv hc.pos hb.pos hu.large hj.pos ho.lp ho.mp).estimate hv
    (point hv hc hb hl hy ho hu hj)
  have hi := integrable_scaled hv hc (defect_cont hv hl hu.toLower hs) (width d h y)
  have hj' := (center_int hv hu.geom hb hs ho).const_mul h
  rw [shift,RayMoment.scaled hu.geom hs hu.pos hc.cut,beta_eq hu.geom hs,
    ← integral_const_mul,← integral_sub hi hj']
  simpa only [sub_mul,mul_assoc] using he

lemma shifts (hv : Calibrated v) (hd : Geometry d) (hl : Label d D)
    (hu : Reference v d D U) (hw : Expansion v d D U W) (hc : Cutoff χ d.r₀ a) :
    ∃ K > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ y ∈ D,
      |shift v d D U χ h y - h * beta v d W y| ≤ K*h^2 := by
  obtain ⟨B,hb⟩ := scales hd
  obtain ⟨L,hl',M,hm,h₁⟩ := order hw
  obtain ⟨P,hp,h₂⟩ := Velocity.jets hw
  obtain ⟨c,_,C,hC,A,_,h₃⟩ := Virial.control hd hu
  have he := (budget_major hv hc.pos hb.pos hC hp hl' hm).nonneg v
  refine ⟨Major.cost v (budget v a B C P L M)+1,by positivity,?_⟩
  filter_upwards [h₁,h₂,h₃] with h h₁ h₂ h₃ y hy
  rw [mul_comm _ (h^2)]
  exact (estimate hv hc hb hl hy h₁ h₃ h₂).trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (sq_nonneg _))

end Corner.RadialCost
