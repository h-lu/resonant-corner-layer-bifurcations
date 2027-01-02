module
public import Resonant.ShellPerturb.Identity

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


lemma combine {x y z : ℝ} (hs : 0 ≤ s) (he : 0 ≤ ε) (hε : ε ≤ 1/2)
    (ha : |1-a| ≤ ε) (hx : |a*x-z| ≤ s*(2*ε)) (hz : |z| ≤ s) (hy : |z-y| ≤ t) :
    |x-y| ≤ 6*s*ε + t := by
  have hp : 1/2 ≤ a := by linarith [(abs_le.mp ha).2]
  have hh : 0 < a := by linarith
  apply (mul_le_mul_iff_right₀ hh).mp
  rw [← abs_of_pos hh,← abs_mul,show a*(x-y) = (a*x-z)+(1-a)*z+a*(z-y) by ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_of_pos hh,mul_add]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left hy hh.le)
  refine (abs_add_le ..).trans ?_
  rw [abs_mul]
  refine (add_le_add hx (mul_le_mul ha hz (abs_nonneg _) he)).trans ?_
  have h := mul_le_mul_of_nonneg_right hp (mul_nonneg hs he)
  linarith

lemma estimate (hd : Geometry d) (hw : ContinuousOn w d.closed) (hz : ContinuousOn z d.closed)
    (hq : ContinuousOn q d.closed) (hφ : ContinuousOn φ d.closed) (hψ : ContinuousOn ψ d.closed)
    (hn : norm₂ d φ = 1) (hs : norm₂ d (w*q) ≤ s) (ht : norm₂ d ((w-z)*q) ≤ t)
    (hc : norm₂ d (ψ-φ) ≤ 2*ε) (hε : ε ≤ 1/2) (ha : |1-a| ≤ ε)
    (hx : a*b = Pairing d (w*q) ψ) :
    |b-Pairing d (z*q) φ| ≤ 6*s*ε+t := by
  have hs' := (show 0 ≤ norm₂ d (w*q) from Real.sqrt_nonneg _).trans hs
  have h₁ := hw.mul hq
  have h₂ := hz.mul hq
  refine combine (z := Pairing d (w*q) φ) hs' ((abs_nonneg _).trans ha) hε ha ?_ ?_ ?_
  · rw [hx,← pair_sub_right hd hψ hφ h₁]
    exact (cauchy hd h₁ (hψ.sub hφ)).trans
      (mul_le_mul hs hc (Real.sqrt_nonneg _) hs')
  · exact (cauchy hd h₁ hφ).trans (by rw [hn,mul_one]; exact hs)
  rw [← pair_sub hd h₁ h₂ hφ,← sub_mul]
  exact (cauchy hd ((hw.sub hz).mul hq) hφ).trans (by rw [hn,mul_one]; exact ht)


end Corner.ShellPerturb
