module
public import Resonant.ShellPerturb.Window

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


lemma Window.test (hw : Window N k l C h r ε γ) (h₃ : 3 ≤ N) (hh : 0 < h) (hh' : h ≤ 1)
    (hs : Size k h s) (hy : Zonal N l Y) (hq : OnDegree l q) (ha : |1-a| ≤ ε)
    (hm : MatrixBound l q (b-μ) s (6*(C*h^(k+1))*ε + C*h^(2*k+2))) :
    Test μ r (μ+s*value N l) γ (h^N) b (a * br Y q) := by
  have ht : s ≤ 0 := by linarith [hs.2,pow_pos hh (k+1)]
  have hg : γ ≤ -s * (gapConstant N/(l:ℝ)^2) :=
    hw.gap.trans (mul_le_mul_of_nonneg_right (by linarith [hs.2])
      (div_nonneg (gapConstant_pos h₃).le (sq_nonneg _)))
  have h₁ := hm.lower h₃ hw.degree hy hq ht hg
  have h₂ := hm.axial h₃ hw.degree hy hq
  rw [show b-μ-s*value N l = b-(μ+s*value N l) by ring] at h₁ h₂
  have h₃' := hw.error.trans (div_le_div_of_nonneg_right
    (mul_le_of_le_one_right hw.positive.le (pow_le_one₀ hh.le hh')) (by norm_num))
  exact fun _ => ⟨large_axis hw.positive h₃' (ha.trans hw.tiny) h₁ h₂,
    small_axis hw.positive hw.error (ha.trans hw.tiny) h₂⟩

structure BlockAt (S : System N h (R h) f δ) (p : Field N) (U : Family N)
    (k l : ℕ) (C r ε γ : ℝ) : Prop where
  ready : Ready p k U R C h
  window : Window N k l C h r ε γ
  loc : Location N l δ h (S.val l) r
  size : Size k h (shift (change U R p h) (S.state l))

namespace BlockAt
variable (P₀ : BlockAt S p U k l C r ε γ)
include P₀

lemma degree (hm : Mode ((shell N).mean p) h (U h) b ψ) (hb : |b-S.val l| ≤ r) :
    ∃ q a, OnDegree l q ∧
      Approx (shell N) h (R h) (S.val l) ε ψ (angularLift (S.state l) q) a := by
  have hw := P₀.window
  obtain ⟨q,a,hq,hu,ha⟩ := profile P₀.ready S (P₀.loc.before hw.radius) hm
    (by linarith [(abs_le.mp hb).2,P₀.loc.low]) hw.radius hw.near
    (by linarith [hw.tiny]) (fun _ => P₀.loc.other S hb)
  exact ⟨q,a,⟨hq,hu⟩,ha⟩

lemma test (hd : Geometry ((shell N).mean p)) (hu : ClassicalField ((shell N).mean p) (U h))
    (hy : Zonal N l Y) (hm : Mode ((shell N).mean p) h (U h) b ψ) :
    Test (S.val l) r (S.val l + shift (change U R p h) (S.state l)*value N l) γ
      (h^N) b (Pairing (shell N) ψ (angularLift (S.state l) Y)) := by
  intro hb
  obtain ⟨q,a,hq,ha⟩ := P₀.degree hm hb
  have he := matrix P₀.ready hd hu S (by linarith [P₀.window.radius,P₀.loc.low] : S.val l ≤ 1)
    hm hq (by linarith [P₀.window.tiny]) ha
  rw [ha.pair S hq (zonal_unit hy)]
  exact P₀.window.test S.dimension S.pos P₀.ready.small P₀.size hy hq ha.near he hb

end BlockAt


end Corner.ShellPerturb
