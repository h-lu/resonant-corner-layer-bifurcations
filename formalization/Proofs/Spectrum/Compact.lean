module
public import Proofs.Spectrum.Local

/-! Global compactness follows from local compactness and the uniform cost of
moving L² mass beyond a large radius. -/
public noncomputable section
namespace Tangential.LineForm
open MeasureTheory Set Filter
open scoped Topology RealInnerProductSpace

lemma norm_sq (f : H) : ‖f‖^2 = ∫ t, f t ^ 2 := by
  rw [← real_inner_self_eq_norm_sq,integral_inner]; simp [sq]

variable {A : Weight}
lemma mass_bound (hA : ∀ t, |t| ≤ A t^2) (u : graph A) {R : ℝ} (hr : 0 < R)
    (hu : ∀ᵐ t, t ∈ Icc (-R) R → |J A u t| ≤ 1/R) :
    R*‖J A u‖^2 ≤ 2 + ‖M A u‖^2 := by
  let S := Icc (-R) R
  have hS : MeasurableSet S := measurableSet_Icc
  have hi : Integrable (S.indicator (fun _ => 1/R)) volume :=
    (integrable_indicator_iff hS).mpr (integrableOn_const (by simp [S]))
  have hI : (∫ t, S.indicator (fun _ => 1/R) t) = 2 := by
    rw [integral_indicator_const _ hS,Real.volume_real_Icc,smul_eq_mul,max_eq_left (by linarith)]
    field_simp; ring
  rw [norm_sq,norm_sq,← integral_const_mul,← hI,← integral_add hi (Lp.memLp _).integrable_sq]
  apply integral_mono_ae (((Lp.memLp _).integrable_sq).const_mul _)
    (hi.add (Lp.memLp _).integrable_sq)
  filter_upwards [hu,weight_ae u] with t ht he
  simp only [Pi.add_apply]
  by_cases hm : t ∈ S
  · rw [indicator_of_mem hm]
    have hh := (sq_le_sq.mpr (by rw [abs_of_pos (by positivity : 0 < 1/R)]; exact ht hm) :
      (J A u t)^2 ≤ (1/R)^2)
    apply (mul_le_mul_of_nonneg_left hh hr.le).trans
    rw [show R * (1 / R)^2 = 1/R by field_simp]
    exact le_add_of_nonneg_right (sq_nonneg _)
  · rw [indicator_of_notMem hm,zero_add,he,mul_pow]
    have h1 : R ≤ |t| := (lt_of_not_ge (fun h => hm (abs_le.mp h))).le
    exact mul_le_mul_of_nonneg_right (h1.trans (hA _)) (sq_nonneg _)

lemma compare_rep (hA : ∀ t, |t| ≤ A t^2) (u v : UnitBall A) {R : ℝ}
    (hr : 0 < R) (hh : ∀ t ∈ Icc (-R) R, dist (rep u.val t) (rep v.val t) < 1/R) :
    R * dist (J A u.val) (J A v.val) ^ 2 ≤ 6 := by
  have h1 : ‖M A (u.val-v.val)‖ ≤ 2 := by
    exact (M_le _).trans ((norm_sub_le _ _).trans (by linarith [u.2,v.2]))
  rw [dist_eq_norm,← map_sub]
  apply (mass_bound hA (u.val - v.val) hr ?_).trans
  · nlinarith [norm_nonneg (M A (u.val-v.val))]
  · rw [map_sub]
    filter_upwards [Lp.coeFn_sub (J A u.val) (J A v.val),rep_ae u.val,rep_ae v.val]
      with t ht hu hv
    intro hm
    rw [ht,Pi.sub_apply,hu,hv]
    exact (hh t hm).le

theorem compact (hA : ∀ t, |t| ≤ A t^2) : IsCompactOperator (J A) := by
  apply (isCompactOperator_iff_isCompact_closure_image_closedBall (J A).toLinearMap
    (zero_lt_one : (0:ℝ) < 1)).mpr
  apply TotallyBounded.isCompact_of_isClosed _ isClosed_closure
  apply TotallyBounded.closure
  rw [Metric.totallyBounded_iff]
  intro ε he
  let R := 8 / ε^2
  have hr : 0 < R := by unfold R; positivity
  obtain ⟨s,hs,hc⟩ := finite_local A R (1/R) (by positivity)
  refine ⟨(fun i : UnitBall A => J A i.val) '' s,hs.image _,?_⟩
  rintro _ ⟨u,hu,rfl⟩
  rw [Metric.mem_closedBall,dist_zero_right] at hu
  let i : UnitBall A := ⟨u,hu⟩
  obtain ⟨j,hj,hh⟩ := hc i
  refine mem_iUnion₂.mpr ⟨_,mem_image_of_mem _ hj,Metric.mem_ball.mpr ?_⟩
  change dist (J A i.val) (J A j.val) < ε
  have hb := compare_rep hA i j hr hh
  by_contra! hn
  have h2 : R * ε ^ 2 ≤ 6 := (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ he.le hn 2) hr.le).trans hb
  rw [show R * ε ^ 2 = 8 by unfold R; field_simp] at h2
  norm_num at h2

end Tangential.LineForm

