module
public import Resonant.Continuation.Absorb

/-! Smooth localization of a C² solution. The weight argument is applied
to an annulus wholly inside the open set. -/
@[expose] public noncomputable section
namespace Corner.UC
open MeasureTheory Set Filter Topology Metric
open scoped RealInnerProductSpace ContDiff
set_option autoImplicit false
variable {N : ℕ} {u V : Field N} {y x : E N} {r : ℝ}

def cutoff (y : E N) (r : ℝ) (x : E N) :=
  Real.smoothTransition ((5*r^2/4 - radius y x) / (r^2/8))

lemma cutoff_smooth (y : E N) (r : ℝ) : ContDiff ℝ 2 (cutoff y r) :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub (smooth_radius y)).div_const _)

lemma localized {z : E N} (hr : 0 < r) (h : radius y z < 9*r^2/8) :
    cutoff y r * u =ᶠ[𝓝 z] u := by
  filter_upwards [((smooth_radius y (k := 1)).continuous.continuousAt.eventually
    (gt_mem_nhds h))] with t ht
  have he : cutoff y r t = 1 := Real.smoothTransition.one_of_one_le
    ((le_div_iff₀ (by positivity)).mpr (by linarith))
  simp [he]

lemma off {z : E N} (hr : 0 < r) (h : 5*r^2/4 < radius y z) :
    cutoff y r * u =ᶠ[𝓝 z] 0 := by
  filter_upwards [((smooth_radius y (k := 1)).continuous.continuousAt.eventually
    (lt_mem_nhds h))] with t ht
  have he : cutoff y r t = 0 := Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht.le) (by positivity))
  simp [he]

lemma inside (hr : 0 < r) (h : radius y x ≤ 5*r^2/4) : x ∈ closedBall y (2*r) := by
  rw [mem_closedBall,dist_eq_norm]
  unfold radius at h
  nlinarith

lemma support (hr : 0 < r) (hz : ∀ x ∈ ball y r, u x = 0)
    (t : E N) (ht : t ∈ tsupport (cutoff y r * u)) :
    r^2 ≤ radius y t ∧ radius y t ≤ 5*r^2/4 := by
  constructor
  · by_contra! h
    apply notMem_tsupport_iff_eventuallyEq.mpr _ ht
    have ht' : t ∈ ball y r := by
      rw [mem_ball,dist_eq_norm]
      unfold radius at h
      nlinarith
    filter_upwards [isOpen_ball.mem_nhds ht'] with z hz' using by simp [hz _ hz']
  · exact le_of_not_gt fun h => notMem_tsupport_iff_eventuallyEq.mpr (off hr h) ht

lemma localize (hr : 0 < r)
    (hu : ∀ x ∈ closedBall y (2*r), ContDiffAt ℝ 2 u x) :
    ContDiff ℝ 2 (cutoff y r * u) := by
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  rcases le_or_gt (radius y x) (5*r^2/4) with h|h
  · exact (cutoff_smooth y r).contDiffAt.mul (hu _ (inside hr h))
  · exact (contDiffAt_const : ContDiffAt ℝ 2 (0 : Field N) x).congr_of_eventuallyEq (off hr h)

lemma zero_beyond (hr : 0 < r)
    (hu : ∀ x ∈ closedBall y (2*r), ContDiffAt ℝ 2 u x)
    (hv : ContinuousOn V (closedBall y (2*r)))
    (he : ∀ x ∈ closedBall y (2*r), -Lap u x + V x*u x = 0)
    (hz : ∀ x ∈ ball y r, u x = 0) (hx : dist x y = r) :
    u =ᶠ[𝓝 x] 0 := by
  have ha := support hr hz
  have hc : HasCompactSupport (cutoff y r * u) :=
    (isCompact_closedBall y (2*r)).of_isClosed_subset (isClosed_tsupport _)
      fun t ht => inside hr (ha t ht).2
  obtain ⟨C,hC⟩ := (isCompact_closedBall y (2*r)).exists_bound_of_continuousOn (hv.pow 2)
  have hb (t) (ht : t ∈ tsupport (cutoff y r * u)) (h : radius y t < 9*r^2/8) :
      (Lap (cutoff y r * u) t)^2 ≤ C*(cutoff y r * u) t ^ 2 := by
    have hh := localized (u := u) hr h
    have hi := inside hr (ha t ht).2
    rw [lap_congr hh,hh.eq_of_nhds,show Lap u t = V t * u t by linarith [he t hi],mul_pow]
    exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hC t hi)) (sq_nonneg _)
  have h₀ : radius y x < 9*(r^2)/8 := by rw [radius,← dist_eq_norm,hx]; nlinarith
  filter_upwards [((smooth_radius y (k := 1)).continuous.continuousAt.eventually
    (gt_mem_nhds h₀))] with t ht
  exact (localized (u := u) hr ht).eq_of_nhds.symm.trans
    (propagate (sq_pos_of_pos hr) (localize hr hu) hc ha hb (by linarith))

end Corner.UC
