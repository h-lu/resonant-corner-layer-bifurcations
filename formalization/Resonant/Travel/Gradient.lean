module
public import Resonant.Travel.Mode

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

lemma gradient_small (hr : 0 < r) (ht : ∀ᶠ i in R.l, ∀ x ∈ T i, closedBall x r ⊆ T' i)
    (h : ∀ᶠ i in R.l, ∀ x ∈ T' i, ContDiffAt ℝ 2 (Y i) x) (hu : Bound R true T' Y)
    (hΔ : Bound R true T' (fun i => Lap (Y i))) :
    Bound R true T (fun i x => ‖fderiv ℝ (Y i) x‖) := by
  refine rapidly.mpr fun K => ?_
  have hc : 0 < Zoom.lip N 1 := by unfold Zoom.lip; positivity
  filter_upwards [ht,h,rapidly.mp hu (K+1),rapidly.mp hΔ (K+1),R.pos,
    R.down.eventually (small_product (Zoom.lip N 1*(1+r^2)) hr)]
    with i ht hi h₁ h₂ hp hh x hx
  rw [abs_norm,← mul_le_mul_iff_right₀ hr]
  have he := Mobile.gradient (x := x) (f := Y i) hr
    (show 0 < (1+r^2)*R.h i^(K+1) by positivity) (fun y hy => by
      have hy' := ht x hx hy
      exact ⟨hi _ hy',(h₁ _ hy').trans (le_mul_of_one_le_left (by positivity) (by nlinarith)),
        mul_le_mul (by linarith) (h₂ _ hy') (abs_nonneg _) (by positivity)⟩)
  rw [Real.rpow_add_one hp.ne'] at he
  exact he.trans (by linarith [mul_le_mul_of_nonneg_right hh (Real.rpow_nonneg hp.le K)])

lemma rim_neighborhood (hd : Geometry d) {D : Set (E N)} (hD : Label d D)
    (hr : 0 < r) (hr' : 4*r < d.r₀) (hx : x ∈ strip d D (2*r) \ band d D r) :
    closedBall x (r/4) ⊆ d.closed \ band d D (r/2) := by
  intro z hz
  have hz' := mem_closedBall.mp hz
  have hi := near_strip hd hD hx.1 (z := z) hr' (by linarith)
  refine ⟨subset_closure (band_domain hd hD hr' hi),fun h => hx.2 ?_⟩
  exact near_strip hd hD (band_sub le_rfl h) (by linarith) (by rw [dist_comm]; linarith)

namespace LowMode
variable (M : LowMode R v S U a δ B D F α Y)
include M

lemma laplacian (hT : ∀ᶠ i in R.l, T i ⊆ (B i).d.closed) (hY : Bound R true T Y) :
    Bound R true T (fun i => Lap (Y i)) := by
  have h := (restricted M.trial.cost hT).sub (extend M.value T)
  refine ((hY.mul_left h).mul_left (inv_power (across R T) (2:ℝ))).congr (over_iff.mpr ?_)
  filter_upwards [M.event,M.trial.regular,hT,R.pos] with i hm h₁ hi hp x hx
  change Lap (Y i) x = (R.h i^(2:ℝ))⁻¹ *
    ((Z (B i).d (F i) (R.h i) x - α i) * Y i x)
  rw [Real.rpow_two,← mode_eq (B i).ok hp h₁.1 hm.2 (hi hx),inv_mul_cancel_left₀ (by positivity)]

lemma rim (hr : 0 < r) (hr' : ∀ᶠ i in R.l, 4*r < (B i).d.r₀) :
    Bound R true (fun i => strip (B i).d (D i) (2*r) \ band (B i).d (D i) r)
      (fun i x => ‖fderiv ℝ (Y i) x‖) := by
  have he := M.off (half_pos hr)
  refine gradient_small (by positivity : 0 < r/4) ?_ ?_ he
    (M.laplacian (Eventually.of_forall fun _ => sdiff_subset) he)
  · filter_upwards [M.trial.label,hr'] with i hD hi x hx
    exact rim_neighborhood (B i).ok hD hr hi hx
  exact M.event.mono fun _ hi _ hx => hi.2.1.1 _ hx.1

end LowMode

end Corner.Travel
