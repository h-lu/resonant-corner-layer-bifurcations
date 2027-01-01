module
public import Resonant.Holo.Circle
public import Mathlib.Topology.ContinuousMap.Units

@[expose] public noncomputable section
namespace Corner.Holo
open Set Filter Topology Metric
open scoped Classical ContDiff Real
set_option autoImplicit false
set_option maxHeartbeats 280000
variable {Y V W : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    {r : ℝ} {z : ℂ}

def diff (r : ℝ) (z : ℂ) : C(Rim r,ℂ) :=
  ⟨fun p => p.val - z, continuous_subtype_val.sub continuous_const⟩

lemma diff_unit (hz : ‖z‖ < r) : IsUnit (diff r z) := by
  refine (diff r z).isUnit_iff_forall_ne_zero.mpr fun p => sub_ne_zero.mpr ?_
  exact fun he => hz.ne (he ▸ mem_sphere_zero_iff_norm.mp p.2)

lemma rec_kernel (hz : ‖z‖ < r) (p : Rim r) :
    (Ring.inverse (diff r z)) p = (p.val-z)⁻¹ := by
  have hh := congrArg (fun a : C(Rim r,ℂ) => a p)
    (Ring.inverse_mul_cancel _ (diff_unit hz))
  exact eq_inv_of_mul_eq_one_left hh

def recover (h : 0 < r) (z : ℂ) (f : C(Rim r,V)) :=
  (2 * π * Complex.I : ℂ)⁻¹ • contour V h (Ring.inverse (diff r z) • f)

lemma recovered [CompleteSpace V] [CompleteSpace W] (h : 0 < r) (hz : ‖z‖ < r)
    (L : V →L[ℂ] W) (f : C(Rim r,V)) (g : ℂ → W) (he : ∀ p : Rim r, L (f p) = g p)
    (hd : DifferentiableOn ℂ g (closedBall 0 r)) :
    L (recover h z f) = g z := by
  rw [recover,map_smul,map_contour,
    ← (hd.mono closure_ball_subset_closedBall).diffContOnCl.two_pi_i_inv_smul_circleIntegral_sub_inv_smul
      (mem_ball_zero_iff.mpr hz)]
  congr 1
  apply circleIntegral.integral_congr h.le
  intro p hp
  simp only [trace,dite_eq_left hp,ContinuousMap.smul_apply',map_smul,rec_kernel hz,he]



lemma analytic_diff (r : ℝ) (z : ℂ) : AnalyticAt ℂ (diff r) z := by
  have h : diff r = fun w : ℂ => diff r 0 - w • (1 : C(Rim r,ℂ)) := by
    funext w
    ext p
    simp [diff]
  rw [h]
  exact analyticAt_const.sub (analyticAt_id.smul analyticAt_const)

lemma analytic_recover (h : 0 < r) {y : Y} {α : Y → ℂ} {F : Y → C(Rim r,V)}
    (ha : AnalyticAt ℂ α y) (hα : ‖α y‖ < r) (hF : AnalyticAt ℂ F y) :
    AnalyticAt ℂ (fun x => recover h (α x) (F x)) y := by
  let _ : IsScalarTower ℂ C(Rim r,ℂ) C(Rim r,V) := ⟨by
    intro c f g
    ext p
    simp only [ContinuousMap.smul_apply', ContinuousMap.smul_apply, smul_assoc]⟩
  let _ : IsBoundedSMul C(Rim r,ℂ) C(Rim r,V) :=
    .of_norm_smul_le fun f g => ((f • g).norm_le (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
      fun p => (norm_smul_le (f p) (g p)).trans (mul_le_mul (f.norm_coe_le_norm p)
        (g.norm_coe_le_norm p) (norm_nonneg _) (norm_nonneg _))
  have hi : AnalyticAt ℂ Ring.inverse (diff r (α y)) := analyticAt_inverse (diff_unit hα).unit
  have hi' : AnalyticAt ℂ (fun x => Ring.inverse (diff r (α x))) y :=
    hi.comp (f := diff r ∘ α) ((analytic_diff r _).comp ha)
  have hb := hi'.smul hF
  have hc := ((contour V h).analyticAt _).comp hb
  exact hc.const_smul (c := (2 * π * Complex.I : ℂ)⁻¹)


end Corner.Holo
