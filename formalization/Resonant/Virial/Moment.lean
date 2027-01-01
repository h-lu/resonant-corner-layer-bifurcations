module
public import Resonant.Virial.Test

@[expose] public noncomputable section
namespace Corner.Virial
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N : ℕ} {d : Data N} {x y : E N} {r C h : ℝ}
open Counting Physical
variable {A K c a t s : ℝ} {u z : E N} {D : Set (E N)} {U : Family N}
    {f g φ : Field N} {W : Coeff N} {v : Normal} {X : E N → E N}

lemma weighted_value (s : Lower d U c C h) (hm : Mode d h (U h) a φ) (hx : x ∈ d.closed) :
    weak d U h a φ (m d h * φ) x =
    m d h x * (h^2 * ‖gradient φ x‖^2 + (Z d U h x-a)*φ x^2) +
      2*d.q x*⟪gradient d.q x,gradient φ x⟫*φ x := by
  have hg := ((m_reg s.geom hx h).differentiableAt (by decide)).hasFDerivAt
  have hf := ((hm.1.1 _ hx).differentiableAt (by decide)).hasFDerivAt
  rw [weak,inner_gradient_left,(hg.mul hf).fderiv]
  simp only [add_apply,smul_apply,smul_eq_mul,
    Pi.mul_apply,← inner_gradient_left,real_inner_self_eq_norm_sq]
  have hv := m_deriv s.geom s.pos hx (gradient φ x)
  rw [← inner_gradient_left] at hv
  linear_combination φ x * hv

lemma absorb (s : Lower d U c C h) (ha : a ≤ 1) (hx : x ∈ d.closed)
    (hA : C+2 ≤ c*A) :
    m d h x / 2 ≤ m d h x * (Z d U h x-a) + (C+2)*(1+A^2) := by
  have hc := s.small
  have hC := s.large
  have hm := m_ge d h x
  have hw := weight_ge s.pos d x
  have hl := s.low x hx
  by_cases he : A ≤ weight d h x
  · have hp : 1 ≤ Z d U h x - a := by
      linarith [mul_le_mul_of_nonneg_left he hc.le]
    linarith only [le_mul_of_one_le_right (zero_le_one.trans hm) hp,hm,
      show 0 < (C+2)*(1+A^2) by positivity]
  have hp : -(C+1) ≤ Z d U h x - a := by linarith [mul_pos hc (zero_lt_one.trans_le hw)]
  have hb : m d h x ≤ 1+A^2 := by
    rw [m,← sq_abs (d.q x / h),abs_div,abs_of_pos s.pos]
    apply add_le_add le_rfl
    have ht := le_of_not_ge he
    rw [weight] at ht
    exact pow_le_pow_left₀ (div_nonneg (abs_nonneg _) s.pos.le) (by linarith) 2
  linarith only [hm,mul_le_mul_of_nonneg_left hp (zero_le_one.trans hm),
    mul_le_mul_of_nonneg_left hb (show 0 ≤ C+2 by positivity)]

lemma cross {p q : ℝ} (hu : ‖u‖ ≤ K) (z : E N) :
    - (q^2 * ‖z‖^2 / 2) - 2*K^2 * p^2 ≤ 2*q*⟪u,z⟫*p := by
  have ht : |⟪u,z⟫| ≤ K*‖z‖ :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hu (norm_nonneg _))
  have hv : -(2*q*⟪u,z⟫*p) ≤ 2*|q| *(K*‖z‖)*|p| := (neg_le_abs (2*q*⟪u,z⟫*p)).trans (by
    rw [abs_mul,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht
      (show 0 ≤ 2*|q| by positivity)) (abs_nonneg p))
  have hs := sq_nonneg (|q| *‖z‖ - 2*K*|p|)
  rw [sub_sq,mul_pow,mul_pow,sq_abs,sq_abs] at hs
  linarith only [hs,hv]

lemma moment_le (s : Lower d U c C h) (hm : Mode d h (U h) a φ) (ha : a ≤ 1)
    (hx : x ∈ d.closed) (hk : ‖gradient d.q x‖ ≤ K) (hA : C+2 ≤ c*A) :
    (1/2) * moment d h φ x ≤ weak d U h a φ (m d h * φ) x +
      ((C+2)*(1+A^2) + 2*K^2) * φ x^2 := by
  rw [moment,weighted_value s hm hx]
  have he : m d h x * h^2 = h^2 + d.q x ^2 := by
    have := s.pos
    rw [m,div_pow]
    field_simp
  linarith only [mul_le_mul_of_nonneg_right (absorb s ha hx hA) (sq_nonneg (φ x)),
    cross (p := φ x) (q := d.q x) hk (gradient φ x),congrArg (· * ‖gradient φ x‖^2) he,
    mul_nonneg (sq_nonneg h) (sq_nonneg ‖gradient φ x‖)]


theorem moment_bound (hd : Geometry d) (hc : 0 < c) (hC : 0 < C) :
    ∃ K > 0, ∀ h, Lower d U c C h → ∀ a ≤ 1, ∀ φ, Mode d h (U h) a φ →
      (∫ x in d.Ω, moment d h φ x) ≤ K := by
  have hq : ContinuousOn (gradient d.q) d.closed :=
    grad_cont (fun _ hx => (hd.gap_smooth _ hx).of_le (by simp))
  obtain ⟨B,hB⟩ := hd.compact.exists_bound_of_continuousOn hq
  let A := (C+2)/c
  have hA : C+2 ≤ c*A := by unfold A; rw [mul_div_cancel₀ _ hc.ne']
  let K := (C+2)*(1+A^2) + 2*B^2
  refine ⟨2*K,by unfold K; positivity,fun h s a ha φ hm => ?_⟩
  obtain ⟨hi,he⟩ := weak_test s hm (f := m d h * φ) (fun _ hx =>
    (m_reg hd hx h).mul ((hm.1.1 _ hx).of_le (by decide)))
  have hj : Integrable (fun x => K * φ x ^2) (volume.restrict d.Ω) :=
    (int hd ((cont hm.1).pow 2)).const_mul K
  have hk : Integrable (fun x => weak d U h a φ (m d h * φ) x + K*φ x^2)
      (volume.restrict d.Ω) := Integrable.add hi hj
  have hl := setIntegral_mono_on ((int hd (moment_cont hd h hm.1)).const_mul ((1:ℝ)/2))
    hk hd.isOpen.measurableSet (fun x hx =>
      moment_le s hm ha (subset_closure hx) (hB _ (subset_closure hx)) hA)
  rw [integral_const_mul,integral_add hi hj,he,integral_const_mul,normalized hm] at hl
  linarith

end Corner.Virial
