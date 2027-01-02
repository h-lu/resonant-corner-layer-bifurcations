module
public import Resonant.SurfaceLift.Derivative

@[expose] public noncomputable section
namespace Corner.SurfaceLift
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 470000
open Physical Outside
open SliceForm (tang tang_inner symmetry perp)
open Virial (divergence)
open Compression (window short)
variable {N n : ℕ} {d : Data N} {x y z e w : E N} {D : Set (E N)} {T : Collar d}
  {f g u p q V : Field N} {X Y : E N → E N} {χ η : Line} {v : Normal} {W : Coeff N}
  {r s t a b c h C K ε δ : ℝ} {i j m : ℕ}
open Surface (C2 Sheet grad energy Rep)
open Compression (lift lift_at lift_out inside lift_near)
variable {B : Sheet N} {A L M : ℝ} {ξ ζ : B.space} {v₁ v₂ : Space B.hd}

structure Bounds (T : Collar d) (χ : Line) (M : ℝ) : Prop where
  pos : 0 < M
  value : ∀ t ∈ window d, |χ t| ≤ M
  diff : ∀ t ∈ window d, |deriv χ t| ≤ M
  foot : ∀ y ∈ d.surface, ∀ t ∈ window d, ‖fderiv ℝ T.π (d.atR y t)‖ ≤ M
  jacobian : ∀ y ∈ d.surface, ∀ t ∈ window d, jac d y t ≤ M

lemma bounds (hd : Geometry d) (T : Collar d) (hc : Cut χ d.r₀) : ∃ M, Bounds T χ M := by
  have hk : IsCompact (window d) := isCompact_Icc
  obtain ⟨b,hb⟩ := SliceForm.metric_bound hd T
  obtain ⟨u,hu⟩ := hk.exists_bound_of_continuousOn hc.2.1.continuous.continuousOn
  obtain ⟨w,hw⟩ := hk.exists_bound_of_continuousOn
    (hc.2.1.continuous_deriv (by simp)).continuousOn
  obtain ⟨a,ha⟩ := (hd.surface_compact.prod hk).exists_bound_of_continuousOn
    (f := fun z : E N × ℝ => jac d z.1 z.2)
    (fun z hz => (Tube.jac_contAt hd hz.1 z.2).continuousWithinAt)
  obtain ⟨M,hm⟩ := exists_gt (max (max b a) (max u w))
  simp only [max_lt_iff] at hm
  refine ⟨M,hb.pos.trans hm.1.1,fun t ht => ?_,fun t ht => ?_,fun y hy t ht => ?_,fun y hy t ht => ?_⟩
  · exact (Real.norm_eq_abs _).ge.trans ((hu t ht).trans hm.2.1.le)
  · exact (Real.norm_eq_abs _).ge.trans ((hw t ht).trans hm.2.2.le)
  · apply (hb.base _ _).trans hm.1.1.le
    have hi := (T.local_info _ (RefBuild.atR_mem hd hy (short T ht))).1
    exact ⟨subset_closure hi,(infDist_le_dist_of_mem hy).trans
      ((tube_distance hd hy t).trans_le (abs_le.mpr ht))⟩
  exact (le_abs_self _).trans ((Real.norm_eq_abs _).ge.trans
    ((ha (y,t) ⟨hy,ht⟩).trans hm.1.2.le))

lemma bound (hd : Geometry d) (hD : Label d D) (hc : Cut χ d.r₀) (hb : Bounds T χ M)
    (hf : C2 D f) (hy : y ∈ D) (ht : t ∈ window d) :
    ‖gradient (bump T D χ f) (d.atR y t)‖ ≤ M*M * ‖grad d f y‖ + M * |f y| := by
  have hp := hb.pos
  apply SliceForm.dual_bound (by positivity)
  intro e
  rw [derivative hd hD T hc hf hy ht]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul,abs_mul,add_mul]
  apply add_le_add
  · have he := (abs_real_inner_le_norm (grad d f y) (fderiv ℝ T.π (d.atR y t) e)).trans
      (mul_le_mul_of_nonneg_left (((fderiv ℝ T.π (d.atR y t)).le_opNorm e).trans
        (mul_le_mul_of_nonneg_right (hb.foot _ (hD.1 hy) _ ht) (norm_nonneg _))) (norm_nonneg _))
    exact (mul_le_mul (hb.value _ ht) he (abs_nonneg _) hp.le).trans_eq (by ring)
  have he := abs_real_inner_le_norm (d.normal y) e
  rw [normal_norm hd (hD.1 hy),one_mul] at he
  exact (mul_le_mul_of_nonneg_left (mul_le_mul (hb.diff _ ht) he (abs_nonneg _) hp.le)
    (abs_nonneg (f y))).trans_eq (by ring)

end Corner.SurfaceLift
