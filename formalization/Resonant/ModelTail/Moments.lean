module
public import Resonant.ModelTail.Confinement

@[expose] public noncomputable section
namespace Corner.ModelTail
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {S : Scale} {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {F G : Line} {a b C h z x t k : ℝ} {i j n m l : ℕ} {α β : ℂ}
  {f g u w : Wave} {p q : Plane} {I J : Axis}
open Words
variable {d e : Letter} {s r : List Letter} {P Q : Strip.Field}
variable {y y' : H} {c : ℝ} {T U : Words.Pairing}
open Away
variable {ι : Type} {R : Regime ι} {A D : ι → Words.Pairing}
  {B K : ι → ℝ} {Y W : ι → Wave} {χ : ι → ℂ} {E : ι → Strip.Field}
variable {H₁ H₂ : ι → Wave → ℂ}
variable {δ : ℝ}
open GraphBounds


def Moments (C t : ℝ) (f : Wave) := ∀ n : ℕ, waveNorm (up n f) ≤ (C*n)^n * t

lemma Moments.base (hf : Moments C t f) : waveNorm f ≤ t := by
  simpa only [show up 0 f = f by funext z x; simp [up],pow_zero,one_mul] using hf 0

lemma Moments.mono (hf : Moments C t f) (hc : 0 ≤ C) (hc' : C ≤ c) (ht : t ≤ k) :
    Moments c k f := by
  have ht' := (Quartic.wave_nonneg _).trans hf.base
  have hh := hc.trans hc'
  intro n
  refine (hf n).trans (mul_le_mul ?_ ht ht' (by positivity))
  exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hc' (by positivity)) _

lemma Moments.zero (hC : 0 ≤ C) (ht : 0 ≤ t) : Moments C t 0 := by
  intro n
  rw [show up n 0 = 0 by funext z x; simp [up],show waveNorm 0 = 0 by
    simp [waveNorm,bracket,cylInt]]
  positivity

lemma ramp (hC : 2 ≤ C) (ht : 0 ≤ t) (n : ℕ) :
    2 * ((n:ℝ)+1) * ((C*n)^n * t) ≤ (C*(↑(n+1:ℕ)))^(n+1) * t := by
  have hc : 0 ≤ C := by linarith
  rw [Nat.cast_add,Nat.cast_one,pow_succ',← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ ht
  exact mul_le_mul (mul_le_mul_of_nonneg_right hC (by positivity))
    (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (by linarith) hc) n)
    (by positivity) (by positivity)

theorem moments (hv : Calibrated v) (H : Rungs.Arc S M h δ)
    (hs : S.L.potential = v.lower) (hc : FlatForm.Control S M h c) (hc' : c ≤ 1)
    (hb : 0 ≤ b) (ha : a ≤ b) (hf : Solves v M h a f u)
    (hC : radius S b ≤ C) (ht : radius S b * waveNorm f ≤ t) (hu : Moments C t u) :
    Moments C t f := by
  have hR := radius_ge S hb
  have hr : 1 ≤ radius S b := by linarith
  have hr' : 0 ≤ radius S b := by linarith
  have hw := Quartic.wave_nonneg f
  have ht' := (Quartic.wave_nonneg u).trans hu.base
  have hC' := hr'.trans hC
  intro n
  induction n with
  | zero =>
    rw [show up 0 f = f by funext z x; simp [up],pow_zero,one_mul]
    exact (le_mul_of_one_le_left hw hr).trans ht
  | succ n ih =>
    let Y := (C*(↑(n+1:ℕ)))^(n+1) * t
    have hramp : 2*((n:ℝ)+1)*waveNorm (up n f) ≤ Y :=
      (mul_le_mul_of_nonneg_left ih (by positivity)).trans (ramp (hR.trans hC) ht' n)
    have hi : radius S b * ((radius S b)^(n+1) * waveNorm f) ≤ Y := by
      rw [mul_left_comm]
      refine mul_le_mul ?_ ht (by positivity) (by positivity)
      apply pow_le_pow_left₀ hr'
      exact hC.trans (le_mul_of_one_le_right hC' (by simp))
    have he := iterate hv H hs hc hc' hb ha hf n
    have h₁ := pow_le_pow_left₀ (Quartic.wave_nonneg _) (hu (n+1)) 2
    have h₂ := pow_le_pow_left₀ (mul_nonneg (by positivity) (Quartic.wave_nonneg _)) hramp 2
    have h₃ := pow_le_pow_left₀ (by positivity) hi 2
    have h₄ := mul_le_mul_of_nonneg_right (le_self_pow₀ hr (show 2 ≠ 0 by decide))
      (sq_nonneg ((radius S b)^(n+1) * waveNorm f))
    apply le_of_sq_le_sq _ (by positivity)
    unfold Y at *
    linarith only [he,h₁,h₂,h₃,h₄,sq_nonneg ((C*(↑(n+1:ℕ)))^(n+1) * t)]

end Corner.ModelTail
