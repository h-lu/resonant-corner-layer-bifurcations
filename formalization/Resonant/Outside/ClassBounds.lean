module
public import Resonant.Outside.Family

/-! Zeroth order class estimates, including the edge of the tube. -/
public noncomputable section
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
variable {D B θ r : ℝ} {M : ℕ}

lemma trace_value (hy : y ∈ d.surface) :
    traceError d u r y = u (d.atR y r) - d.p (d.atR y r) - |d.q (d.atR y r)| := by
  by_cases hr : r = 0
  · subst r
    simp [traceError,Data.atR,hy.2]
  · simp [traceError,hr]

lemma trace_bound (hm : Member d B M θ h u) (hy : y ∈ d.surface) (hr : |r| < d.r₀) :
    abs (u (d.atR y r) - d.p (d.atR y r) - |d.q (d.atR y r)|) ≤ B*h := by
  have ha := hm.2.2.2.1 y hy r hr 0 (Nat.zero_le _)
  rw [← trace_value hy]
  simpa [covNorm,cov,Real.sqrt_sq_eq_abs] using ha

lemma exterior (hm : Member d B M θ h u) (hx : x ∈ d.closed) (ho : x ∉ d.strip) :
    0 ≤ u x-d.p x := by
  have he := (abs_le.mp (hm.2.2.2.2 x ⟨hx,ho⟩)).1
  unfold Data.m at he
  linarith [abs_nonneg (d.q x)]

lemma class_lower (hm : Member d B M θ h u) (hx : x ∈ d.closed) :
    -(B*h) ≤ u x-d.p x := by
  by_cases hi : x ∈ d.strip
  · obtain ⟨y,hy,r,hr,rfl⟩ := hi
    have he := (abs_le.mp (trace_bound hm hy (abs_lt.mpr hr))).1
    linarith [abs_nonneg (d.q (d.atR y r))]
  exact (neg_nonpos.mpr (mul_nonneg hm.2.1.le hm.1.1.le)).trans (exterior hm hx hi)

lemma locate (hm : Member d B M θ h u) (hx : x ∈ d.closed) (hn : u x < d.p x) :
    |d.q x| ≤ B*h := by
  have hi : x ∈ d.strip := by
    by_contra hi
    exact (sub_nonneg.mp (exterior hm hx hi)).not_gt hn
  obtain ⟨y,hy,r,hr,rfl⟩ := hi
  have he := (abs_le.mp (trace_bound hm hy (abs_lt.mpr hr))).1
  linarith

lemma Pair.lap_lower (s : Pair d h c C D U v) (hm : Member d B M θ h (U-v)) (hx : x ∈ d.Ω) :
    -(B^2/h) ≤ Lap v x := by
  have hh := s.upper.pos
  apply le_of_mul_le_mul_left _ (pow_pos hh 3)
  rw [s.equation hx,mul_neg,← mul_div_assoc]
  have he : h^3*B^2/h = (B*h)^2 := by field_simp
  rw [he]
  have hu := class_lower hm (subset_closure hx)
  nlinarith only [sq_nonneg (v x-B*h),
    mul_le_mul_of_nonneg_right hu (s.nonneg x (subset_closure hx))]

end Corner.Outside
