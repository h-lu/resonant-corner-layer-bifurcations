module
public import Resonant.Variation.Propagation
public import Mathlib.Analysis.Complex.LocallyUniformLimit

/-! Time difference quotients. A fixed point of the complex disk has
its own second derivative bound, sufficient to bound the renormalized
increments at that point on a compact time interval. -/
@[expose] public noncomputable section
namespace Corner.Variation
open MeasureTheory Set Filter Topology Metric
open scoped ContDiff NNReal Real ComplexConjugate
set_option autoImplicit false
variable {f : ℂ → ℂ} {x w : ℂ} {r R : ℝ}
variable {t a d h C : ℝ} {g : ℝ → ℂ}

def step (d : ℝ) (n : ℕ) : ℝ := d / 2^n
def slopeAt (g : ℝ → ℂ) (t h : ℝ) := h⁻¹ • (g (t+h) - g t)

lemma step_pos (hd : 0 < d) (n) : 0 < step d n := by unfold step; positivity
lemma step_le (hd : 0 < d) (n) : step d n ≤ d :=
  div_le_self hd.le (one_le_pow₀ (by norm_num))
lemma step_succ (d : ℝ) (n) : step d (n+1) = step d n / 2 := by
  rw [step,step,pow_succ,div_div]
lemma step_limit (hd : 0 < d) : Tendsto (step d) atTop (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall fun n => (step_pos hd n).ne'⟩
  exact tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))

lemma slope_error (hh : 0 < h)
    (hs : ∀ u ∈ Icc t (t+h), ContDiffAt ℝ 2 g u)
    (hC : ∀ u ∈ Icc t (t+h), ‖deriv (deriv g) u‖ ≤ C) :
    ‖slopeAt g t h - deriv g t‖ ≤ C * h := by
  have ha : t ∈ Icc t (t+h) := ⟨le_rfl,by linarith⟩
  have hb : t+h ∈ Icc t (t+h) := ⟨by linarith,le_rfl⟩
  have hpos := (norm_nonneg _).trans (hC t ha)
  let G := fun u : ℝ => g u - u • deriv g t
  have hg (u) (hu : u ∈ Icc t (t+h)) : HasDerivAt G (deriv g u - deriv g t) u := by
    have this := ((hs u hu).differentiableAt (by decide)).hasDerivAt.sub
      ((hasDerivAt_id' u).smul_const (deriv g t))
    rw [one_smul] at this
    exact this
  have hB (u) (hu : u ∈ Icc t (t+h)) : ‖deriv G u‖ ≤ C*h := by
    rw [(hg u hu).deriv]
    apply (convex_Icc t (t+h)).norm_image_sub_le_of_norm_deriv_le
      (fun v hv => ((hs v hv).derivWithin (by decide : (1:ℕ∞ω) + 1 ≤ 2)).differentiableAt
        (by decide)) hC ha hu |>.trans
    rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hu.1)]
    exact mul_le_mul_of_nonneg_left (by linarith [hu.2]) hpos
  have hu := (convex_Icc t (t+h)).norm_image_sub_le_of_norm_deriv_le
    (fun u hu => (hg u hu).differentiableAt) hB ha hb
  have he : h • (slopeAt g t h - deriv g t) = G (t+h) - G t := by
    simp only [slopeAt,smul_sub,smul_inv_smul₀ hh.ne',G,add_smul]
    abel
  rw [← he,norm_smul,add_sub_cancel_left,Real.norm_eq_abs,abs_of_pos hh,mul_comm (C*h)] at hu
  exact (mul_le_mul_iff_right₀ hh).mp hu

lemma step_mem (ht : t ∈ closedBall a d) (hd : 0 < d) (n) {u : ℝ}
    (hu : u ∈ Icc t (t+step d n)) : u ∈ closedBall a (2*d) := by
  rw [mem_closedBall,Real.dist_eq,abs_le] at ht ⊢
  constructor <;> linarith [hu.1,hu.2,step_le hd n]

lemma step_bound (ht : t ∈ closedBall a d) (hd : 0 < d)
    (hs : ∀ u ∈ closedBall a (2*d), ContDiffAt ℝ 2 g u)
    (hC : ∀ u ∈ closedBall a (2*d), ‖deriv (deriv g) u‖ ≤ C) (n) :
    ‖(2:ℝ)^n • (slopeAt g t (step d (n+1)) - slopeAt g t (step d n))‖ ≤ 2*C*d := by
  have ha := (norm_nonneg _).trans (hC t (closedBall_subset_closedBall (by linarith) ht))
  have h (m) : ‖slopeAt g t (step d m) - deriv g t‖ ≤ C*step d m :=
    slope_error (step_pos hd m) (fun u hu => hs u (step_mem ht hd m hu))
      (fun u hu => hC u (step_mem ht hd m hu))
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
  refine (mul_le_mul_of_nonneg_left ((norm_sub_le_norm_sub_add_norm_sub _ (deriv g t) _).trans
    (add_le_add (h (n+1)) ((norm_sub_rev ..).le.trans (h n)))) (by positivity)).trans ?_
  rw [step_succ,step]
  field_simp
  nlinarith

end Corner.Variation
