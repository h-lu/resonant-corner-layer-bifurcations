module
public import Resonant.ShellPerturb.Select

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


structure Window (N k l : ℕ) (C h r ε γ : ℝ) : Prop where
  degree : 1 ≤ l
  radius : 0 < r
  small : r ≤ 1
  coarse : h^3 ≤ r
  near : C*h^(k+1) ≤ r*ε
  tiny : ε ≤ 1/16
  shift_small : 2*h^(k+1) ≤ r/4
  positive : 0 < γ
  inside : γ ≤ r
  gap : γ ≤ h^(k+1)/4 * (gapConstant N/(l:ℝ)^2)
  error : 6*(C*h^(k+1))*ε + C*h^(2*k+2) ≤ γ*h^N/128

structure Location (N l : ℕ) (δ h μ r : ℝ) : Prop where
  low : μ+r ≤ 1
  upper : 4*r ≤ δ-μ
  angular : 4*r ≤ 4/9*(h^2*l)

def Size (k : ℕ) (h s : ℝ) := s ∈ Icc (-2*h^(k+1)) (-(h^(k+1))/4)

lemma Size.small (hs : Size k h s) (hh : 0 < h) : |s| ≤ 2*h^(k+1) := by
  rw [abs_le]
  have := pow_pos hh (k+1)
  exact ⟨by linarith [hs.1],by linarith [hs.2]⟩

lemma Window.threshold (hw : Window N k l C h r ε γ) (h₃ : 3 ≤ N)
    (hh : 0 < h) (hs : Size k h s) (μ : ℝ) :
    |μ+s*value N l-μ| ≤ r/4 := by
  rw [add_sub_cancel_left,abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg s) (value_bound h₃ l)).trans
    ((hs.small hh).trans hw.shift_small)

lemma Location.gap (S : System N h u f δ) (hl : Location N l δ h (S.val l) r)
    (hb : Level (shell N) h u b) (hn : b ≠ S.val l) :
    4*r ≤ |b-S.val l| :=
  (le_min hl.upper hl.angular).trans (S.gap hb hn)

lemma Location.before (hl : Location N l δ h μ r) (hr : 0 < r) : μ < δ := by
  linarith [hl.upper]

lemma Location.other (S : System N h u f δ) (hl : Location N l δ h (S.val l) r)
    (hc : |b-S.val l| ≤ r) (ha : Level (shell N) h u a) (hn : a ≠ S.val l) :
    r ≤ |a-b| := by
  have ht := hl.gap S ha hn
  have hh : 0 ≤ r := (abs_nonneg _).trans hc
  linarith [abs_sub_le a b (S.val l)]


end Corner.ShellPerturb
