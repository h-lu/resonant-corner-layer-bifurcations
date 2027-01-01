module
public import Resonant.ShellPerturb.Angle

@[expose] public noncomputable section
namespace Corner.ShellPerturb
open Set Filter Topology Metric MeasureTheory
open scoped Classical ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 350000
open Physical Nonlinear Folds Reduce Locality
variable {N i j k l n m : ℕ} {d e : Data N} {B B' : Base N} {v : Normal}
  {a b c r s t ε δ μ h C M : ℝ} {φ ψ u w p q z : Field N} {F G R U : Family N}
  {x y : E N} {J : Finset ℕ}
open Shell ShellInvariant ShellLevels RadialGround SeedEstimate
variable {χ η f g : Line} {I : ℝ} {D : Built v (0 : Field N) R} {H : Built v (seed N k I χ) U}
  {hd : Geometry ((shell N).mean p)} {hN : 2 ≤ N}
open Angular Harmonic ShellRadial
variable {S : System N h (R h) f δ} {Y W : Field N}
variable {γ ρ τ ξ β : ℝ}


lemma OnDegree.schwarz (hN : 2 ≤ N) (hy : OnDegree l Y) (hq : OnDegree l q) :
    br Y q ^ 2 ≤ 1 := by
  have ht := br_cauchy hN hy.solid.reg.continuous hq.solid.reg.continuous
  rwa [hy.normalized,hq.normalized,one_mul] at ht

lemma MatrixBound.lower (hm : MatrixBound l q t s τ)
    (hN : 3 ≤ N) (hl : 1 ≤ l) (hy : Zonal N l Y) (hq : OnDegree l q)
    (hs : s ≤ 0) (hg : γ ≤ -s * (gapConstant N/(l:ℝ)^2)) :
    γ * (1 - br Y q ^ 2) ≤ t - s*value N l + τ := by
  have hd := deficit hN hl hy hq
  have hv := hm q hq
  rw [hq.normalized,mul_one] at hv
  have hu := (zonal_unit hy).schwarz (by omega) hq
  refine (mul_le_mul_of_nonneg_right hg (sub_nonneg.mpr hu)).trans ?_
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left hd (neg_nonneg.mpr hs)).trans
    (by linarith only [(abs_le.mp hv).1])

lemma MatrixBound.axial (hm : MatrixBound l q t s τ)
    (hN : 3 ≤ N) (hl : 1 ≤ l) (hy : Zonal N l Y) (hq : OnDegree l q) :
    |t-s*value N l| * |br Y q| ≤ τ := by
  have hh := hm Y (zonal_unit hy)
  rw [zonal_value hN hl hy hq.solid,← mul_assoc,← sub_mul,abs_mul] at hh
  exact hh

lemma large_axis (hg : 0 < γ) (ht : τ ≤ γ/128) (ha : |1-a| ≤ 1/16)
    (hl : γ*(1-ξ^2) ≤ β+τ) (hb : |β| * |ξ| ≤ τ) (he : β < γ/8) :
    1/2 < (a*ξ)^2 ∧ |β| ≤ γ/32 := by
  have h₁ : 3/4 < ξ^2 := by
    apply lt_of_mul_lt_mul_left _ hg.le
    linarith
  have h₂ : 1/2 ≤ |ξ| := by
    nlinarith [_root_.sq_abs ξ,abs_nonneg ξ]
  have h₃ : 3/4 ≤ a^2 := by nlinarith [(abs_le.mp ha).2]
  constructor
  · rw [mul_pow]
    linarith only [mul_le_mul h₃ h₁.le (by norm_num) (sq_nonneg a)]
  linarith only [hb,mul_le_mul_of_nonneg_left h₂ (abs_nonneg β),ht,hg]

lemma small_axis (hg : 0 < γ) (ht : τ ≤ γ*ρ/128) (ha : |1-a| ≤ 1/16)
    (hb : |β| * |ξ| ≤ τ) (he : γ/8 ≤ β) : |a*ξ| ≤ ρ := by
  have hx := mul_le_mul_of_nonneg_right (he.trans (le_abs_self β)) (abs_nonneg ξ)
  have hu : |a| ≤ 2 := by rw [abs_le]; constructor <;> linarith [(abs_le.mp ha).1,(abs_le.mp ha).2]
  rw [abs_mul]
  refine (mul_le_mul_of_nonneg_right hu (abs_nonneg ξ)).trans ?_
  apply (mul_le_mul_iff_right₀ hg).mp
  linarith only [hx,hb,ht,mul_nonneg hg.le (abs_nonneg ξ)]


end Corner.ShellPerturb
