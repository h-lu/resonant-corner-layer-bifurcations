module
public import Resonant.Away.Balls
public import Resonant.Folds.Compact
public import Resonant.Outside.Test

@[expose] public noncomputable section
namespace Corner.Away
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N : ℕ} {d : Data N} {x y : E N} {r C h : ℝ}
open Physical Nonlinear Folds
variable {B : Base N} {u v p q : X B} {f g : Field N}


lemma s_modulus (B : Base N) :
    ∃ K > 0, ∀ (u : X B) (x y : B.d.closed),
      dist (S B u x) (S B u y) ≤ K*‖u‖ * dist x y := by
  obtain ⟨K,hK⟩ := banach_steinhaus (g := quotient B) quotient_bound
  refine ⟨|K|+1,by positivity,fun u x y => ?_⟩
  by_cases he : x = y
  · simp [he]
  have hk := ((quotient B (x,y)).le_opNorm u).trans
    (mul_le_mul_of_nonneg_right ((hK _).trans
      (show K ≤ |K|+1 by linarith [le_abs_self K])) (norm_nonneg _))
  rw [quotient_eq,div_le_iff₀ (dist_pos.mpr he)] at hk
  exact hk

lemma mean_lower (hr : 0 < r) (hy : ball y r ⊆ B.d.Ω) {a : ℝ}
    (ha : 0 ≤ a) (he : ∀ z ∈ ball y r, a ≤ |extn u z|) :
    (r^N * omega N) * a^2 ≤ ‖emb B u‖^2 := by
  have hI : IntegrableOn (fun x => extn u x * extn u x) B.d.Ω :=
    (mem u).integrable_mul (mem u)
  rw [← real_inner_self_eq_norm_sq, ← pair_inner,pair_field,Pairing,
    ← Outside.ball_volume y hr, ← smul_eq_mul,← setIntegral_const]
  refine le_trans (integral_mono_ae (integrableOn_const (measure_ball_lt_top.ne))
    (hI.mono_set hy) ?_) (setIntegral_mono_set hI
      (Eventually.of_forall fun _ => mul_self_nonneg _) (Eventually.of_forall hy))
  filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
  have h := pow_le_pow_left₀ ha (he z hz) 2
  rw [sq_abs] at h
  simpa only [sq] using h

lemma mean_estimate (hr : 0 < r) (hr' : r ≤ 1) (hy : ball y r ⊆ B.d.Ω)
    {a : ℝ} (he : ∀ z ∈ ball y r, a ≤ |extn u z|) :
    a ≤ ‖emb B u‖ / (r^N * Real.sqrt (omega N)) := by
  have hw := Outside.omega_pos N
  rw [le_div_iff₀ (by positivity)]
  by_cases ha : 0 ≤ a
  · have hh := mean_lower hr hy ha he
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [mul_pow,mul_pow,Real.sq_sqrt hw.le]
    refine le_trans ?_ hh
    rw [mul_comm (a^2)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (pow_le_of_le_one (by positivity) (pow_le_one₀ hr.le hr')
        (by decide)) hw.le) (sq_nonneg _)
  exact (mul_nonpos_of_nonpos_of_nonneg (not_le.mp ha).le (by positivity)).trans (norm_nonneg _)


/-- The error term involving the input can be absorbed on polynomial
length scales. The second term measures only the output in L². -/
lemma s_estimate (B : Base N) :
    ∃ K > 0, ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ u : X B,
      ‖S B u‖ ≤ K*r*‖u‖ + ‖emb B (S B u)‖ / (r^N * Real.sqrt (omega N)) := by
  obtain ⟨C,hC,hb⟩ := testing_balls B.ok
  obtain ⟨L,hL,hl⟩ := s_modulus B
  have hw := Outside.omega_pos N
  refine ⟨L*(C+1),by positivity,?_⟩
  filter_upwards [hb,eventually_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (Iio_mem_nhds (show (0:ℝ) < 1 by norm_num))] with r hr hp h1 u
  change 0 < r at hp
  change r < 1 at h1
  rw [ContinuousMap.norm_le _ (by positivity)]
  intro x
  rw [Real.norm_eq_abs,← extn_apply]
  apply le_closed B.ok (extn_cont _).abs continuousOn_const _ x x.2
  filter_upwards [ae_restrict_mem B.ok.isOpen.measurableSet] with z hz
  obtain ⟨y,hy,he⟩ := hr z (subset_closure hz) hz
  refine sub_le_iff_le_add'.mp (mean_estimate (u := S B u) hp h1.le hy ?_)
  intro w hw
  have hz' := subset_closure hz
  have hw' := subset_closure (hy hw)
  have ht : dist z w ≤ (C+1)*r := by
    rw [add_mul,one_mul]
    exact (dist_triangle z y w).trans (add_le_add he (by rw [dist_comm]; exact (mem_ball.mp hw).le))
  have hs := (hl u ⟨z,hz'⟩ ⟨w,hw'⟩).trans (mul_le_mul_of_nonneg_left ht (by positivity))
  rw [Real.dist_eq] at hs
  rw [extn_eq _ hw']
  change |extn (S B u) z| - _ ≤ _
  rw [extn_eq _ hz']
  linarith only [hs,abs_sub_abs_le_abs_sub (S B u ⟨z,hz'⟩) (S B u ⟨w,hw'⟩)]

end Corner.Away
