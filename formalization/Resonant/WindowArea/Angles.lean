module
public import Resonant.WindowArea.Parts

@[expose] public noncomputable section
namespace Corner.WindowArea
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {v : Normal} {Y : Cylinder} {L : Levels} {ψ : Traveling}
    {N k n m j i M : ℕ} {a b c r s t C A B H p θ ε δ ρ η h x y D : ℝ}
    {d : Data N} {U : Family N} {f : Field N} {σ : Bool}
open Centers MeanWindow SingularPatch
open scoped ENNReal
open WindowGap
variable {ι X : Type} {I : Set ℝ} {V : ι → Set ℝ} {R : ℝ} {z : ℕ → ℕ → ℝ}
open WindowSum
variable {S : Scheme v Y L p} {T C₀ : ℝ} {gen : Bool} {K : Set ℝ}
open WindowRate
open scoped Real
variable {q : ℝ × ℝ → ℝ≥0∞} {w : ℝ≥0∞}

lemma positive (hv : Calibrated v) (hr : r ∈ ringRange v) : 0 < r :=
  (half_pos (Real.sqrt_pos.mpr hv.a_pos)).trans hr.1

lemma bounds (hv : Calibrated v) (hr : r ∈ ringRange v) :
    Real.sqrt v.a/r ∈ Ioo 1 2 := by
  rw [mem_Ioo,lt_div_iff₀ (positive hv hr),div_lt_iff₀ (positive hv hr)]
  constructor <;> linarith [hr.1,hr.2]

lemma radial_eq (hr : 0 < r) (t : ℝ) :
    radius (r*Real.cos t) (r*Real.sin t) = r := by
  rw [radius,mul_pow,mul_pow,← mul_add,Real.cos_sq_add_sin_sq,mul_one,Real.sqrt_sq hr.le]

lemma cos_pos (ht : t ∈ Ioo 0 (π/2)) : 0 < Real.cos t :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1,Real.pi_pos],ht.2⟩

lemma sin_pos (ht : t ∈ Ioo 0 (π/2)) : 0 < Real.sin t :=
  Real.sin_pos_of_pos_of_lt_pi ht.1 (ht.2.trans (half_lt_self Real.pi_pos))

lemma spot (hv : Calibrated v) (hρ : 0 < Y.ρ) (hy : Y.toroidal = true)
    (hr : r ∈ ringRange v) (ht : t ∈ Ioo 0 (π/2)) :
    Spot v Y (r*Real.cos t) (r*Real.sin t) := by
  have hp := positive hv hr
  refine ⟨hρ,mul_pos hp (cos_pos ht),(mul_pos hp (sin_pos ht)).le,.inl hy,?_⟩
  rw [ratioAt,radial_eq hp]
  exact bounds hv hr

lemma fraction_eq (hv : Calibrated v) (hr : 0 < r) (t : ℝ) :
    fraction v (r*Real.cos t) (r*Real.sin t) = Real.cos t ^ 2 := by
  rw [fraction,ratioAt,radial_eq hr,← mul_assoc,div_mul_cancel₀ _ hr.ne',
    mul_pow,Real.sq_sqrt hv.a_pos.le]
  field_simp [hv.a_pos.ne']

lemma left_part (ht : t ∈ Ioo 0 (π/6)) : Real.cos t ^ 2 ∈ outer := by
  have h₁ := Real.cos_lt_cos_of_nonneg_of_le_pi ht.1.le
    (show π/6 ≤ π by linarith [Real.pi_pos]) ht.2
  rw [Real.cos_pi_div_six] at h₁
  have h₂ := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl
    (show t ≤ π by linarith [Real.pi_pos,ht.2]) ht.1
  rw [Real.cos_zero] at h₂
  have hp := Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 3)
  right
  constructor <;> nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]

lemma right_part (ht : t ∈ Ioo (π/3) (π/2)) : Real.cos t ^ 2 ∈ outer := by
  have h₁ := Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity)
    (show t ≤ π by linarith [Real.pi_pos,ht.2]) ht.1
  rw [Real.cos_pi_div_three] at h₁
  have hp := cos_pos (show t ∈ Ioo 0 (π/2) from ⟨by linarith [ht.1,Real.pi_pos],ht.2⟩)
  exact .inl ⟨sq_pos_of_pos hp,by nlinarith⟩

end Corner.WindowArea
