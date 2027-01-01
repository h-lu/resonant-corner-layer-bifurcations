module
public import Resonant.PolePath.Basics

@[expose] public noncomputable section
namespace Corner.PolePath
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Crossing Centers
open InverseSquare (Roots Expanding inverse)
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {f g : Line} {a b x y z h c r s t C A B ε δ ρ η : ℝ} {n m j i : ℕ}
  {K : Set ℝ} {U : ℝ → Levels} {σ τ : Bool} {l k d q : ℕ}
  {H : InverseSquare.Family} {S : Meridian.Scale}
variable {E : ℕ → ℕ → Set ℝ} {F : Set ℝ}
open ShapeStrip (Block)
open Away (Regime)
variable {P : Revolution} {G : Block v P} {ι : Type} {R : Regime ι} {N D : ι → ℕ}
  {X Y T : ι → ℝ}
open PoleCount (Double Point Local)
variable {X₁ X₂ : ι → ℝ}
variable (H₀ : Double G K x R N D s σ Y T)

def slope (x y h t : ℝ) := h^2*((t^2)⁻¹-(h^2)⁻¹)/(y-x)
def dilation (h t : ℝ) := t^2/h^2
def rate (x y h t : ℝ) := (dilation h t-1)/(y-x)

lemma slope_error (h₁ : 0 < x) (h₂ : y-x ≠ 0) (hv : 0 < v.a)
    (he : |(t^2)⁻¹ - (h^2)⁻¹ - (y^2-x^2)*(n:ℝ)^2/v.a| ≤ |y-x| * C) :
    |slope x y h t - (y+x)*(h*x*n)^2/(x^2*v.a)| ≤ h^2*C := by
  have hk : slope x y h t - (y+x)*(h*x*n)^2/(x^2*v.a) =
      h^2 * ((t^2)⁻¹ - (h^2)⁻¹ - (y^2-x^2)*(n:ℝ)^2/v.a) / (y-x) := by
    unfold slope
    field_simp
    ring
  rw [hk,abs_div,abs_mul,abs_of_nonneg (sq_nonneg _),div_le_iff₀ (abs_pos.mpr h₂),
    mul_assoc,mul_comm C]
  exact mul_le_mul_of_nonneg_left he (sq_nonneg _)

include H₀

lemma slope_limit : Tendsto (fun i => slope x (Y i) (R.h i) (T i)) R.l (𝓝 (2*s/x)) := by
  have hx := xpos H₀
  have hv := G.cal.a_pos
  obtain ⟨C,hC,h⟩ := identity H₀
  have ht := (((near H₀).add_const x).mul (horizontal H₀)).div_const (x^2*v.a)
  rw [show (x+x)*(v.a*s)/(x^2*v.a) = 2*s/x by field_simp; ring] at ht
  have hz := (R.zero.pow 2).mul_const C
  rw [zero_pow (by decide),zero_mul] at hz
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using ht.sub hz :
    Tendsto (fun i => (Y i+x)*(R.h i*x*N i)^2/(x^2*v.a) - R.h i^2*C) R.l (𝓝 (2*s/x)))
    (by simpa using ht.add hz :
    Tendsto (fun i => (Y i+x)*(R.h i*x*N i)^2/(x^2*v.a) + R.h i^2*C) R.l (𝓝 (2*s/x))) ?_ ?_
  all_goals
    filter_upwards [h,apart H₀] with i he hi
    linarith only [abs_le.mp (slope_error hx hi hv he)]

lemma dilation_limit : Tendsto (fun i => dilation (R.h i) (T i)) R.l (𝓝 1) := by
  have ht := (((slope_limit H₀).mul (nearby H₀)).add_const 1)
  rw [mul_zero,zero_add] at ht
  have he := ht.inv₀ one_ne_zero
  rw [inv_one] at he
  refine he.congr' ?_
  filter_upwards [apart H₀,R.pos,points H₀] with i hi hh hy
  have hp := hy.2.1
  unfold slope dilation
  rw [div_mul_cancel₀ _ hi]
  field_simp
  ring

lemma rate_limit : Tendsto (fun i => rate x (Y i) (R.h i) (T i)) R.l (𝓝 (-2*s/x)) := by
  have ht := ((slope_limit H₀).mul (dilation_limit H₀)).neg
  rw [mul_one,← neg_div,← neg_mul] at ht
  refine ht.congr' ?_
  filter_upwards [R.pos,points H₀] with i hh hy
  have hp := hy.2.1
  unfold rate slope dilation
  field_simp
  ring

lemma ratio_limit : Tendsto (fun i => T i / R.h i) R.l (𝓝 1) := by
  have ht := (dilation_limit H₀).sqrt
  rw [Real.sqrt_one] at ht
  refine ht.congr' ?_
  filter_upwards [R.pos,points H₀] with i hh hy
  rw [dilation,← div_pow,Real.sqrt_sq (div_nonneg hy.2.1.le hh.le)]

lemma time_zero : Tendsto T R.l (𝓝[>] 0) := by
  have ht := (ratio_limit H₀).mul R.zero
  rw [mul_zero] at ht
  exact tendsto_nhdsWithin_iff.mpr
    ⟨ht.congr' (R.pos.mono fun _ hi => div_mul_cancel₀ _ hi.ne'),
      (points H₀).mono fun _ hi => hi.2.1⟩

lemma horizontal_limit :
    Tendsto (fun i => rate x (Y i) (R.h i*x) (T i*Y i)) R.l (𝓝 (2*(1-s)/x)) := by
  have hx := xpos H₀
  have ht := (((rate_limit H₀).mul ((near H₀).pow 2)).add ((near H₀).add_const x)).div_const (x^2)
  rw [show (-2*s/x*x^2+(x+x))/x^2 = 2*(1-s)/x by field_simp; ring] at ht
  refine ht.congr' ?_
  filter_upwards [R.pos,apart H₀] with i hh he
  unfold rate dilation
  field_simp
  ring

lemma vertical_limit {D₀ : ι → ℕ} (ht : Tendsto (fun i => (R.h i*D₀ i)^2) R.l (𝓝 a)) :
    Tendsto (fun i => ((T i*D₀ i)^2-(R.h i*D₀ i)^2)/(Y i-x)) R.l (𝓝 (-2*s/x*a)) := by
  refine ((rate_limit H₀).mul ht).congr' ?_
  filter_upwards [R.pos,apart H₀] with i hh he
  unfold rate dilation
  field_simp

end Corner.PolePath
