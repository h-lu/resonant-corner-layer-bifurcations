module
public import Resonant.Cubic.Concavity
public import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-! The explicit comparison family. Here `b₀ = 2 c²`. -/
@[expose] public noncomputable section
namespace Corner.Cubic
open MeasureTheory Filter Set Topology
open scoped ContDiff
set_option autoImplicit false

def T (c t : ℝ) := Real.tanh (c*t)
def Q (c t : ℝ) := (Real.cosh (c*t))⁻¹
def W (c t : ℝ) := (6 * T c t ^ 2 - 4)*c^2
def first (c t : ℝ) := Q c t ^ 3
def nextEven (c t : ℝ) := Q c t * (5*T c t ^ 2 - 1)

variable {c : ℝ}

lemma Q_pos (c t : ℝ) : 0 < Q c t := inv_pos.mpr (Real.cosh_pos _)
@[simp] lemma T_zero (c : ℝ) : T c 0 = 0 := by simp [T]
@[simp] lemma Q_zero (c : ℝ) : Q c 0 = 1 := by simp [Q]
@[simp] lemma W_zero (c : ℝ) : W c 0 = -4*c^2 := by simp [W]
lemma complement (c t : ℝ) : 1 - T c t ^ 2 = Q c t ^ 2 := by
  have h := (Real.cosh_pos (c*t)).ne'
  rw [T,Real.tanh_eq_sinh_div_cosh,Q]
  field_simp
  linarith [Real.cosh_sq_sub_sinh_sq (c*t)]

lemma dT (c t : ℝ) : HasDerivAt (T c) (c*(1-T c t ^ 2)) t := by
  rw [complement]
  convert (Real.hasDerivAt_tanh (c*t)).comp t ((hasDerivAt_id' t).const_mul c) using 1
  · rfl
  · unfold Q
    ring

lemma dQ (c t : ℝ) : HasDerivAt (Q c) (-c * Q c t * T c t) t := by
  convert ((Real.hasDerivAt_cosh (c*t)).comp t
    ((hasDerivAt_id' t).const_mul c)).inv (Real.cosh_pos _).ne' using 1
  · rfl
  · simp only [T,Real.tanh_eq_sinh_div_cosh,Q,Function.comp_apply]
    ring

lemma dW (c t : ℝ) : HasDerivAt (W c) (12*c^3*T c t*(1-T c t ^ 2)) t := by
  convert ((((dT c t).pow 2).const_mul 6).sub_const 4).mul_const (c^2) using 1
  · rfl
  · ring

lemma ddW_zero (c : ℝ) : HasDerivAt (deriv (W c)) (12*c^4) 0 := by
  rw [show deriv (W c) = fun t => 12*c^3*T c t*(1-T c t ^ 2) from
    funext fun t => (dW c t).deriv]
  convert ((dT c 0).const_mul (12*c^3)).mul (((dT c 0).pow 2).const_sub 1) using 1
  simp
  ring

lemma W_energy (c t : ℝ) :
    deriv (W c) t ^ 2 = 2/3 * (W c t + 4*c^2)*(W c t - 2*c^2)^2 := by
  rw [(dW c t).deriv,W]
  ring

lemma dfirst (c t : ℝ) : HasDerivAt (first c) (-3*c*Q c t^3*T c t) t := by
  convert (dQ c t).pow 3 using 1
  · rfl
  · ring

lemma ddfirst (c t : ℝ) :
    HasDerivAt (deriv (first c)) ((2*W c t - -(5*c^2))*first c t) t := by
  rw [show deriv (first c) = fun t => -3*c*Q c t^3*T c t from
    funext fun t => (dfirst c t).deriv]
  convert (((dQ c t).pow 3).const_mul (-3*c)).mul (dT c t) using 1
  simp only [W,first,Pi.pow_apply]
  ring

lemma dnext (c t : ℝ) :
    HasDerivAt (nextEven c) (c*Q c t*T c t*(11-15*T c t^2)) t := by
  convert (dQ c t).mul ((((dT c t).pow 2).const_mul 5).sub_const 1) using 1
  · rfl
  · simp only [Pi.pow_apply]
    ring

lemma ddnext (c t : ℝ) :
    HasDerivAt (deriv (nextEven c)) ((2*W c t - 3*c^2)*nextEven c t) t := by
  rw [show deriv (nextEven c) = fun t => c*Q c t*T c t*(11-15*T c t^2) from
    funext fun t => (dnext c t).deriv]
  convert (((dQ c t).const_mul c).mul (dT c t)).mul
    ((((dT c t).pow 2).const_mul 15).const_sub 11) using 1
  simp only [W,nextEven,Pi.pow_apply,Pi.mul_apply]
  ring

variable (hc : 0 < c)
include hc

lemma W_lt (t : ℝ) : W c t < 2*c^2 := by
  unfold W
  have h := complement c t
  have h' := sq_pos_of_pos (Q_pos c t)
  exact mul_lt_mul_of_pos_right (by linarith) (sq_pos_of_pos hc)

lemma T_mono : StrictMono (T c) := by
  refine strictMono_of_deriv_pos fun t => ?_
  rw [(dT c t).deriv,complement]
  exact mul_pos hc (sq_pos_of_pos (Q_pos c t))

lemma T_nonneg (t : ℝ) (ht : 0 ≤ t) : 0 ≤ T c t :=
  (T_zero c).symm.trans_le ((T_mono hc).monotone ht)

lemma T_lim : Tendsto (T c) atTop (𝓝 1) :=
  Real.tendsto_tanh_atTop.comp (tendsto_id.const_mul_atTop hc)
lemma Q_lim : Tendsto (Q c) atTop (𝓝 0) :=
  (Real.tendsto_cosh_atTop.comp (tendsto_id.const_mul_atTop hc)).inv_tendsto_atTop

lemma first_lim : Tendsto (first c) atTop (𝓝 0) ∧ Tendsto (deriv (first c)) atTop (𝓝 0) := by
  constructor
  · simpa using! (Q_lim hc).pow 3
  · rw [show deriv (first c) = fun t => -3*c*Q c t^3*T c t from
      funext fun t => (dfirst c t).deriv]
    simpa using (((Q_lim hc).pow 3).const_mul (-3*c)).mul (T_lim hc)

lemma next_lim : Tendsto (nextEven c) atTop (𝓝 0) ∧ Tendsto (deriv (nextEven c)) atTop (𝓝 0) := by
  constructor
  · simpa using! (Q_lim hc).mul ((((T_lim hc).pow 2).const_mul 5).sub_const 1)
  · rw [show deriv (nextEven c) = fun t => c*Q c t*T c t*(11-15*T c t^2) from
      funext fun t => (dnext c t).deriv]
    simpa using (((Q_lim hc).const_mul c).mul (T_lim hc)).mul
      ((((T_lim hc).pow 2).const_mul 15).const_sub 11)

lemma next_node : ∃ r, 0 < r ∧ nextEven c r = 0 ∧
    (∀ t, 0 ≤ t → t < r → nextEven c t < 0) ∧ (∀ t, r < t → 0 < nextEven c t) := by
  let p : Line := fun t => 5*T c t ^ 2
  have hm : StrictMonoOn p (Ici 0) := by
    intro s hs t _ h
    exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ (T_mono hc h) (T_nonneg hc _ hs)
      (by decide : (2:ℕ) ≠ 0)) (by norm_num)
  have hlim : Tendsto p atTop (𝓝 5) := by simpa [p] using ((T_lim hc).pow 2).const_mul 5
  obtain ⟨t,ht,hpt⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (hlim.eventually (lt_mem_nhds (by norm_num : (1:ℝ)<5)))).exists
  have hp : Continuous p := continuous_const.mul
    ((continuous_iff_continuousAt.mpr fun t => (dT c t).continuousAt).pow 2)
  obtain ⟨r,hr,he⟩ := intermediate_value_Icc ht.le hp.continuousOn
    (show 1 ∈ Icc (p 0) (p t) from ⟨by simp [p],hpt.le⟩)
  have hr₀ := hr.1.lt_of_ne (by rintro rfl; simp [p] at he)
  refine ⟨r,hr₀,?_,fun t ht htr => ?_,fun t ht => ?_⟩
  · change Q c r * (p r-1) = 0
    rw [he,sub_self,mul_zero]
  · exact mul_neg_of_pos_of_neg (Q_pos _ _) (sub_neg.mpr ((hm ht hr.1 htr).trans_eq he))
  · exact mul_pos (Q_pos _ _) (sub_pos.mpr (he.symm.trans_lt (hm hr.1 (hr.1.trans ht.le) ht)))

end Corner.Cubic
