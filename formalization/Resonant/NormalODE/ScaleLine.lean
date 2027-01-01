module
public import Resonant.NormalODE.Spectrum

@[expose] public noncomputable section
namespace Corner.NormalODE
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {O K : Set X} {x y e : X} {F G U : X → Line} {σ t s : ℝ}
    {m n : ℤ} {i j k l : ℕ} {p q : X → ℝ} {u f V : Line}


variable {r b c d : ℝ} {g w : Line}

/-- The dilation parameter is the positive cube root of the slope. -/
def scaled (V : Line) (r : ℝ) : Line := fun t => r^2 * V (r*t)
def push (r : ℝ) (u : Line) : Line := fun t => u (r*t)
def pull (r : ℝ) (f : Line) : Line := fun t => (r^2)⁻¹ * f (r⁻¹*t)

lemma push_inverse (hr : 0 < r) (f : Line) : push r⁻¹ (push r f) = f := by
  ext s; simp [push,mul_inv_cancel_left₀ hr.ne']

lemma push_smooth (r : ℝ) (h : ContDiff ℝ 2 u) : ContDiff ℝ 2 (push r u) :=
  h.comp (contDiff_const.mul contDiff_id)

lemma push_sq (hr : 0 < r) (h : Integrable (fun s => u s^2)) :
    Integrable (fun s => push r u s ^ 2) :=
  (integrable_comp_mul_left_iff (fun s => u s ^ 2) hr.ne').mpr h

lemma push_orthogonal (hr : 0 < r) (c : ℝ) (h : OrthogonalLine f u) :
    OrthogonalLine (fun s => c * f (r*s)) (push r u) := by
  have e : (fun s => push r u s * (c * f (r*s))) =
      fun s => c * (u (r*s) * f (r*s)) := by ext s; unfold push; ring
  unfold OrthogonalLine
  rw [e,integral_const_mul, Measure.integral_comp_mul_left (fun s => u s*f s),h.2,smul_zero,mul_zero]
  exact ⟨((integrable_comp_mul_left_iff (fun s => u s*f s) hr.ne').mpr h.1).const_mul c,rfl⟩

lemma undo_orthogonal (hr : 0 < r) (hc : 0 < c)
    (h : OrthogonalLine (fun s => c * f (r*s)) u) : OrthogonalLine f (push r⁻¹ u) := by
  have ht := push_orthogonal (inv_pos.mpr hr) c⁻¹ h
  simpa only [mul_inv_cancel_left₀ hr.ne',inv_mul_cancel_left₀ hc.ne'] using ht

lemma push_poly (hr : 0 < r) (h : PolynomialGrowth u) : PolynomialGrowth (push r u) := by
  obtain ⟨C,hC,k,hk⟩ := h
  refine ⟨C*(1+r)^k,by positivity,k,fun s => ?_⟩
  rw [push,mul_assoc,← mul_pow]
  exact (hk _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (by rw [abs_mul,abs_of_pos hr]; nlinarith [abs_nonneg s]) _) hC.le)

lemma A_push (r : ℝ) (V : Line) (hs : ContDiff ℝ 2 u) (t : ℝ) :
    A (scaled V r) (push r u) t = r^2 * A V u (r*t) := by
  unfold push; simp only [A,scaled,iteratedDeriv_comp_const_mul hs]
  ring

lemma A_pull (hr : 0 < r) (hs : ContDiff ℝ 2 u) (V : Line) (t : ℝ) :
    A V (push r⁻¹ u) t = (r^2)⁻¹ * A (scaled V r) u (r⁻¹*t) := by
  unfold push; simp only [A,scaled,iteratedDeriv_comp_const_mul hs,mul_inv_cancel_left₀ hr.ne']
  field_simp

lemma solve_push (hr : 0 < r) (h : ShiftedSolve V (pull r f) u (b / r^2)) :
    ShiftedSolve (scaled V r) f (push r u) b := by
  refine ⟨push_smooth _ h.1,push_sq hr h.2.1,fun t => ?_⟩
  rw [A_push _ _ h.1,push]
  have he := h.2.2 (r*t)
  rw [pull,inv_mul_cancel_left₀ hr.ne'] at he
  field_simp at he
  linarith

lemma solve_pull (hr : 0 < r) (h : ShiftedSolve (scaled V r) f u b) :
    ShiftedSolve V (pull r f) (push r⁻¹ u) (b / r^2) := by
  refine ⟨push_smooth _ h.1,push_sq (inv_pos.mpr hr) h.2.1,fun t => ?_⟩
  rw [A_pull hr h.1,push,pull,← h.2.2]
  ring

lemma regular_iff (hr : 0 < r) :
    RegularShift (scaled V r) b ↔ RegularShift V (b/r^2) := by
  have hn (u : Line) (hu : LineMode V (-(b/r^2)) u) : push r u ≠ 0 := by
    intro h
    have h0 := push_inverse hr u
    rw [h,show push r⁻¹ 0 = 0 from rfl] at h0
    have hh := hu.2.2.1
    rw [← h0] at hh
    simp at hh
  constructor
  · rintro h ⟨u,hu⟩
    have he : ∀ t, A (scaled V r) (push r u) t = -b * push r u t := by
      intro t
      rw [A_push r V hu.1,hu.2.2.2,push]
      field_simp
    obtain ⟨_,_,hw⟩ := normalized_mode (push_smooth _ hu.1) (push_sq hr hu.2.1) he (hn u hu)
    exact h ⟨_,hw⟩
  · rintro h ⟨u,hu⟩
    have he : ∀ t, A V (push r⁻¹ u) t = -(b/r^2) * push r⁻¹ u t := by
      intro t
      rw [A_pull hr hu.1,hu.2.2.2,push]
      ring
    have hne : push r⁻¹ u ≠ 0 := by
      intro hz
      have h0 := push_inverse (inv_pos.mpr hr) u
      rw [hz,show push (r⁻¹)⁻¹ 0 = 0 from rfl] at h0
      have hh := hu.2.2.1
      rw [← h0] at hh
      simp at hh
    obtain ⟨_,_,hw⟩ := normalized_mode (push_smooth _ hu.1)
      (push_sq (inv_pos.mpr hr) hu.2.1) he hne
    exact h ⟨_,hw⟩

end Corner.NormalODE
