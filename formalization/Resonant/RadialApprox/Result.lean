module
public import Resonant.RadialApprox.Ground

@[expose] public noncomputable section
namespace Corner.RadialApprox
open Set Filter Topology Metric MeasureTheory
open scoped Classical ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 350000
variable {N n k : ℕ} {v : Normal} {R : Family N} {a b c s r t h : ℝ}
  {i j : Bool} {f g u w : Line} {U V W : ℝ → Line} {K S : Set ℝ}
open Velocity
open ShellPolar ShellRadial RadialGround
open ShellInvariant ScaledLine
variable {D : Built v (0 : Field N) R} {χ η : Line} {L μ ν δ M : ℝ}
variable {C : ℝ} {V₀ : Line}
variable {κ : Line → ℝ} {d : ℝ} {l : ℕ}
open RadialGap

open ShellLevels Harmonic

def Accurate (v : Normal) (χ : Line) (C : ℝ) {F : Field N} (S : System N h F V₀ δ) :=
  ∀ l, h^2*eigen N l ≤ v.a + δ/2 →
    S.val l < δ ∧ |S.val l - (h^2*eigen N l-v.a)| ≤ C*h^2 ∧
    dot N (S.state l-trial v χ h) (S.state l-trial v χ h) ≤ C*h^2

lemma accurate (hN : 2 ≤ N) (hv : Calibrated v) (D : Built v (0 : Field N) R)
    (hc : Cut χ (1/5)) (hs : ∀ s, 0 ≤ χ s) (hd : 0 < δ) :
    ∃ C > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ S : System N h (R h) (ShellInvariant.potential R h) δ,
      Accurate v χ C S := by
  have ha := hv.a_pos
  let d := δ/2
  have he : 0 < d := half_pos hd
  obtain ⟨C,hC,hq⟩ := quasi hN hv D hc hs (M := v.a+d) (by positivity)
  let A := 2*(C+C/d)
  let B := C/d^2+(C+C/d^2)^2
  have hA : 0 < A := by unfold A; positivity
  refine ⟨max A B,hA.trans_le (le_max_left _ _),?_⟩
  filter_upwards [hq,small hC he] with h hq ht S l hl
  have hp := System.parameter_nonneg l hN h
  obtain ⟨κ,hκ⟩ := S.barrier _ hp
  have hw := hq _ ((abs_of_nonneg hp).trans_le hl)
  have hr : h^2*eigen N l-v.a + d ≤ δ := by unfold d; linarith
  exact ⟨hw.below hN ht S.cont (S.ground l) hr,
    (hw.level hN ht S.cont (S.ground l) hr hκ).trans
      (mul_le_mul_of_nonneg_right (le_max_left A B) (sq_nonneg _)),
    (hw.state hN ht S.cont (S.ground l) hr hκ).trans
      (mul_le_mul_of_nonneg_right (le_max_right A B) (sq_nonneg _))⟩

theorem radial (hN : 3 ≤ N) (hv : Calibrated v) (D : Built v (0 : Field N) R) :
    ∃ χ, Cut χ (1/5) ∧ (∀ s, 0 ≤ χ s) ∧ ∃ δ > 0, ∃ C > 0, ∀ᶠ h in 𝓝[>] (0:ℝ),
      ∃ S : System N h (R h) (ShellInvariant.potential R h) δ, Accurate v χ C S := by
  obtain ⟨χ,hχ,hc⟩ := trial_cut
  obtain ⟨δ,hδ,he⟩ := ShellInvariant.systems hN hv D
  obtain ⟨C,hC,ht⟩ := accurate (by omega) hv D hχ hc hδ
  refine ⟨χ,hχ,hc,δ,hδ,C,hC,?_⟩
  filter_upwards [he,ht] with h hh ht
  exact ⟨hh.some,ht hh.some⟩

end Corner.RadialApprox
