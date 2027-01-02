module
public import Resonant.Travel.Power
public import Resonant.RankOne.Radii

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

lemma mean_gain (hr : 0 < r) (hc : ∀ᶠ i in R.l, ContinuousOn (Y i) (B i).d.closed)
    (ht : ∀ᶠ i in R.l, ∀ x ∈ T i, closedBall x r ⊆ T' i)
    (hs : ∀ᶠ i in R.l, T' i ⊆ (B i).d.Ω)
    (hd : ∀ᶠ i in R.l, ∀ x ∈ T' i, DifferentiableAt ℝ (W i) x ∧ Y i x = W i x)
    (hg : Bound R false T' (fun i x => ‖fderiv ℝ (W i) x‖))
    (hm : Cost R true (mass B Y)) : Bound R true T Y := by
  obtain ⟨L,hL,hg⟩ := cover hg
  refine rapidly.mpr fun K => ?_
  let s := |K| + L + 1
  have h₀ : 0 < s := by unfold s; positivity
  have he : K < -L + s := by unfold s; linarith [le_abs_self K]
  have hw := omega_pos N
  have hq := hm.mul ((inv_power R (s*N)).mul (Cost.const R (Real.sqrt (omega N))⁻¹))
  filter_upwards [hc,ht,hs,hd,hg,hq (-L+s),R.scale,(R.rpow h₀).eventually (Iic_mem_nhds hr),
    shrink_bound R he 2 one_pos] with i hc ht hs hd hg hm hp hi he x hx
  have hp₀ := hp.1
  have hp₁ : 0 < R.h i^s := Real.rpow_pos_of_pos hp.1 _
  have hsub := (closedBall_subset_closedBall (x := x) (show R.h i^s ≤ r from hi)).trans (ht x hx)
  have hb := ball_subset_closedBall.trans hsub
  have ha : |Y i x| - R.h i^(-L+s) ≤ mass B Y i / ((R.h i^s)^N * Real.sqrt (omega N)) := by
    refine mean_estimate hp₁ (Real.rpow_le_one hp.1.le hp.2 h₀.le) (hb.trans hs) ?_
    intro z hz
    have hz' := subset_closure (hs (hb hz))
    rw [extn_eq _ hz',← read_sample _ hc ⟨z,hz'⟩]
    have hx' := mem_closedBall_self (x := x) hp₁.le
    have hl := (convex_closedBall x (R.h i^s)).norm_image_sub_le_of_norm_fderiv_le
      (f := W i) (fun w hw => (hd w (hsub hw)).1)
      (fun w hw => by simpa only [abs_norm] using hg w (hsub hw)) hx' (ball_subset_closedBall hz)
    rw [← dist_eq_norm z x,Real.norm_eq_abs] at hl
    have hh := hl.trans (mul_le_mul_of_nonneg_left (mem_ball.mp hz).le (Real.rpow_nonneg hp.1.le _))
    rw [← Real.rpow_add hp.1,abs_sub_comm] at hh
    change |Y i x| - _ ≤ |Y i z|
    rw [(hd x (hsub hx')).2,(hd z (hb hz)).2]
    linarith [abs_sub_abs_le_abs_sub (W i x) (W i z)]
  have hm' : mass B Y i / ((R.h i ^ s)^N * Real.sqrt (omega N)) ≤ R.h i ^ (-L+s) := by
    rw [div_eq_mul_inv,mul_inv,← Real.rpow_mul_natCast hp.1.le]
    exact (le_abs_self _).trans hm
  linarith

lemma difference_grad (hy : ∀ᶠ i in R.l, ∀ x ∈ T i, DifferentiableAt ℝ (Y i) x)
    (hw : ∀ᶠ i in R.l, ∀ x ∈ T i, DifferentiableAt ℝ (W i) x)
    (ha : Cost R false α)
    (h₁ : Bound R false T (fun i x => ‖fderiv ℝ (Y i) x‖))
    (h₂ : Bound R false T (fun i x => ‖fderiv ℝ (W i) x‖)) :
    Bound R false T (fun i x => ‖fderiv ℝ (Y i - α i • W i) x‖) := by
  refine Cost.of_le (Rate.add h₁ (Rate.prod (extend ha T) h₂
    (Eventually.of_forall fun _ => norm_nonneg _))) (over_iff.mpr ?_)
  filter_upwards [hy,hw] with i hi hj x hx
  simp only [eval,norm_norm,fderiv_sub (hi x hx) ((hj x hx).const_smul (α i)),
    fderiv_const_smul (hj x hx)]
  exact (norm_sub_le ..).trans_eq (by rw [norm_smul])

end Corner.Travel
