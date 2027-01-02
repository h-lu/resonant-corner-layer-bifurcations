module
public import Resonant.Travel.Sign

@[expose] public noncomputable section
namespace Corner.Travel
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 440000
open Physical Outside Nonlinear Folds Reduce Away Locality RankOne Mobile
variable {N : ℕ} {d e : Data N} {x y z : E N} {u w f g φ ψ : Field N}
  {U V : Refs N} {S : Set (Data N)} {v : Normal} {δ : Line}
  {i j k n : ℕ} {a b c h r s t L K C ε : ℝ}
  {ι : Type} {R : Regime ι} {B B' : ι → Base N} {D T T' : ι → Set (E N)}
  {F G : ι → Family N} {Y W : ι → Field N} {α β : ι → ℝ} {I : ι → ℕ}

lemma envelope {X : Type} [NormedAddCommGroup X] {u : ι → X} (h : Cost R false u) :
    ∃ L > (0:ℝ), ∀ᶠ i in R.l, ‖u i‖ ≤ R.h i ^ (-L) := by
  obtain ⟨c,hc,b,hb⟩ := (show Variation.Growth _ _ _ from h)
  refine ⟨|b|+1,by positivity,?_⟩
  filter_upwards [hb,R.scale,R.down.eventually (small_product c one_pos)]
    with i hi hp ht
  have hexp : -(|b| + 1) ≤ b - 1 := by linarith [neg_le_abs b]
  refine hi.2.trans (le_trans ?_ (Real.rpow_le_rpow_of_exponent_ge hp.1 hp.2 hexp))
  rw [Real.rpow_sub_one hp.1.ne',le_div_iff₀ hp.1,mul_right_comm]
  exact mul_le_of_le_one_left (Real.rpow_nonneg hp.1.le b) ht

lemma cover (h : Bound R false T Y) :
    ∃ L > (0:ℝ), ∀ᶠ i in R.l, ∀ x ∈ T i, |Y i x| ≤ R.h i ^ (-L) := by
  obtain ⟨L,hL,he⟩ := envelope h
  exact ⟨L,hL,over_iff.mp he⟩

lemma gradient_bound (hr : 0 < r) (ht : ∀ᶠ i in R.l, ∀ x ∈ T i, closedBall x r ⊆ T' i)
    (h : ∀ᶠ i in R.l, ∀ x ∈ T' i, ContDiffAt ℝ 2 (Y i) x) (hu : Bound R false T' Y)
    (hΔ : Bound R false T' (fun i => Lap (Y i))) :
    Bound R false T (fun i x => ‖fderiv ℝ (Y i) x‖) := by
  obtain ⟨A,_,ha⟩ := cover hu
  obtain ⟨C,_,hc⟩ := cover hΔ
  have he := (Cost.const R (r⁻¹ * Zoom.lip N 1)).mul ((Cost.power R (-A)).add
    ((Cost.const R (r^2)).mul (Cost.power R (-C))))
  refine Cost.of_le (extend he T) (over_iff.mpr ?_)
  filter_upwards [ht,h,ha,hc,R.pos] with i ht hi h₁ h₂ hp x hx
  change ‖‖fderiv ℝ (Y i) x‖‖ ≤ ‖r⁻¹ * Zoom.lip N 1 * (R.h i ^ (-A) + r^2 * R.h i ^ (-C))‖
  have hl : 0 < Zoom.lip N 1 := by unfold Zoom.lip; positivity
  rw [norm_norm,Real.norm_of_nonneg (by positivity),mul_assoc,le_inv_mul_iff₀ hr]
  apply Mobile.gradient hr (by positivity)
  intro z hz
  have hz' := ht x hx hz
  exact ⟨hi _ hz',(h₁ _ hz').trans (le_add_of_nonneg_right (by positivity)),
    (mul_le_mul_of_nonneg_left (h₂ _ hz') (sq_nonneg _)).trans (le_add_of_nonneg_left (by positivity))⟩

lemma LowMode.lap_poly (M : LowMode R v S U a δ B D F α Y) :
    Bound R false (closed B) (fun i => Lap (Y i)) := by
  have h := M.trial.cost.sub (extend M.value (closed B))
  refine ((M.cost.mul_left h).mul_left (inv_power _ (2:ℝ))).congr (over_iff.mpr ?_)
  filter_upwards [M.event,M.trial.regular,R.pos] with i hm h₁ hp x hx
  change Lap (Y i) x = (R.h i^(2:ℝ))⁻¹ *
    ((Z (B i).d (F i) (R.h i) x - α i) * Y i x)
  rw [Real.rpow_two,← mode_eq (B i).ok hp h₁.1 hm.2 hx,inv_mul_cancel_left₀ (by positivity)]

lemma LowMode.grad_poly (M : LowMode R v S U a δ B D F α Y) (hr : 0 < r)
    (hr' : ∀ᶠ i in R.l, 4*r < (B i).d.r₀) :
    Bound R false (tube B D r) (fun i x => ‖fderiv ℝ (Y i) x‖) := by
  refine gradient_bound hr ?_ ?_ M.cost M.lap_poly
  · filter_upwards [M.trial.label,hr'] with i hD hi x hx z hz
    exact subset_closure (band_domain (B i).ok hD hi (near_strip (B i).ok hD
      (band_sub le_rfl hx) hi (by linarith [mem_closedBall.mp hz])))
  exact M.event.mono fun _ hi _ hx => hi.2.1.1 _ hx

end Corner.Travel
