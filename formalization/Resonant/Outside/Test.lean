module
public import Resonant.Outside.Second

/-! A physical cutoff at one interface point at scale h. -/
@[expose] public noncomputable section
namespace Corner.Outside
open Set Filter MeasureTheory Topology Metric TopologicalSpace TauCeti Physical
open scoped ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
variable {N : ℕ} {d : Data N} {hd : Geometry d} {h : ℝ} {u v : Field N}
variable {z w : Space hd} {F : Field N}
set_option maxHeartbeats 900000
open Nonlinear
variable {c C : ℝ} {U : Field N}
variable {x y : E N} {K R : ℝ}

def bump (N) : ContDiffBump (0 : E N) := ⟨1/2,1,by norm_num,by norm_num⟩

def test (h : ℝ) (y x : E N) := bump N (h⁻¹ • (x-y))

lemma test_reg (h : ℝ) (y : E N) : ContDiff ℝ 1 (test h y) :=
  (bump N).contDiff.comp ((contDiff_id.sub contDiff_const).const_smul _)

lemma test_nonneg (h : ℝ) (y x : E N) : 0 ≤ test h y x := (bump N).nonneg

lemma test_le (h : ℝ) (y x : E N) : test h y x ≤ 1 := (bump N).le_one

lemma test_inner (hh : 0 < h) (hx : x ∈ closedBall y (h/2)) : test h y x = 1 := by
  apply (bump N).one_of_mem_closedBall
  rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hh)]
  change _ ≤ (1:ℝ)/2
  rw [inv_mul_le_iff₀ hh,← dist_eq_norm]
  simpa [div_eq_mul_inv] using mem_closedBall.mp hx

lemma test_outer (hh : 0 < h) (hx : x ∉ closedBall y h) :
    test h y x = 0 ∧ gradient (test h y) x = 0 := by
  have he : test h y =ᶠ[𝓝 x] (0 : Field N) := by
    filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hx] with z hz
    apply (bump N).zero_of_le_dist
    rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hh),
      le_inv_mul_iff₀ hh,← dist_eq_norm]
    change h*1 ≤ dist z y
    rw [mul_one]
    exact le_of_not_ge (mt mem_closedBall.mpr hz)
  refine ⟨he.eq_of_nhds,?_⟩
  apply ext_inner_right ℝ
  intro v
  rw [inner_gradient_left,he.fderiv_eq]; simp

lemma test_uniform (N : ℕ) : ∃ K > (0:ℝ), ∀ h : ℝ, 0 < h → ∀ y x : E N,
    ‖gradient (test h y) x‖ ≤ K/h := by
  obtain ⟨K,hK⟩ := ((bump N).hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
    ((bump N).contDiff (n := 1) |>.continuous_fderiv (by simp))
  refine ⟨max 1 K,lt_max_of_lt_left one_pos,fun h hh y x => ?_⟩
  let T := fun x => h⁻¹ • (x-y)
  have hd : HasFDerivAt T (h⁻¹ • ContinuousLinearMap.id ℝ (E N)) x :=
    ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const y).const_smul (h⁻¹)
  have hb := ((bump N).contDiff (n := 1)).differentiable (by simp) (T x)
  rw [norm_gradient_eq_norm_fderiv]
  change ‖fderiv ℝ ((bump N : Field N) ∘ T) x‖ ≤ _
  rw [(hb.hasFDerivAt.comp x hd).fderiv]
  refine (ContinuousLinearMap.opNorm_comp_le ..).trans ?_
  rw [div_eq_mul_inv]
  refine mul_le_mul ((hK _).trans (le_max_right ..)) ?_ (norm_nonneg _) (by positivity)
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hh)]
  exact mul_le_of_le_one_right (inv_pos.mpr hh).le ContinuousLinearMap.norm_id_le

lemma ball_volume (y : E N) (hh : 0 < h) : volume.real (ball y h) = h^N * omega N := by
  rw [Measure.addHaar_real_ball_of_pos volume y hh]
  simp [omega,E]

lemma closed_volume (y : E N) (hh : 0 ≤ h) : volume.real (closedBall y h) = h^N * omega N := by
  rw [Measure.addHaar_real_closedBall volume y hh]
  simp [omega,E]

lemma omega_pos (N : ℕ) : 0 < omega N := measureReal_ball_pos volume _ one_pos

lemma test_cube (hd : Geometry d) (hh : 0 < h) (hi : closedBall y h ⊆ d.Ω) :
    (h/2)^N * omega N ≤ cube d (test h y) := by
  have hsub : closedBall y (h/2) ⊆ d.Ω := (closedBall_subset_closedBall (half_le_self hh.le)).trans hi
  have hm : IntegrableOn (fun x => test h y x ^ 3) d.Ω :=
    ((test_reg h y).continuous.continuousOn.pow 3).integrableOn_compact hd.compact |>.mono_set
      subset_closure
  have hs := setIntegral_mono_set (s := closedBall y (h/2)) hm (Eventually.of_forall fun x =>
    pow_nonneg (test_nonneg h y x) 3) (Eventually.of_forall fun _ hx => hsub hx)
  rw [setIntegral_congr_fun measurableSet_closedBall
    (g := fun _ => (1:ℝ)) (fun _ hx => by rw [test_inner hh hx,one_pow]),
    setIntegral_const,smul_eq_mul,mul_one,closed_volume _ (by positivity)] at hs
  exact hs

end Corner.Outside
