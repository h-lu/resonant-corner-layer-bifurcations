module
public import Resonant.Falloff.Barrier

@[expose] public noncomputable section
namespace Corner.Falloff
open Set Filter Topology Metric MeasureTheory TopologicalSpace NormalODE
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {F G U V : ℝ → Line} {f g u a : Line} {v : Normal} {M : Cylinder}
  {k j i n m : ℕ} {r h s t z x y b C : ℝ} {l q : ℤ}

open Envelope
variable {A B R D σ τ : ℝ}


lemma response (hv : Calibrated v) (hf : Fast F) (hu : Response v F U) :
    Light U := by
  refine ⟨hu.1,fun b hb => ?_⟩
  obtain ⟨R,hR,hr⟩ := growth hv b
  obtain ⟨A,hA,h₁⟩ := hf b hb
  obtain ⟨B,hB,h₂⟩ := hu.1.bound 0
  have hh (x z) : |U x z| ≤ A+B := (show |U x z| ≤ B by simpa using h₂ z x).trans
    (le_add_of_nonneg_left hA.le)
  have hg (x z) : |F x z| ≤ (A+B)*Real.exp (-(b*|z|)) :=
    (h₁ x z).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hB.le) (Real.exp_pos _).le)
  refine ⟨(A+B)*Real.exp (b*R),by positivity,fun x z => ?_⟩
  rcases le_total |z| R with h|h
  · rw [mul_assoc,← Real.exp_add]
    exact (hh x z).trans (le_mul_of_one_le_right (by positivity)
      (Real.one_le_exp_iff.mpr (by linarith [mul_le_mul_of_nonneg_left h hb.le])))
  obtain ⟨σ,hσ,hz⟩ : ∃ σ, Side σ ∧ σ * |z| = z := by
    rcases le_total 0 z with h|h
    · exact ⟨1,Or.inr rfl,by rw [one_mul,abs_of_nonneg h]⟩
    exact ⟨-1,Or.inl rfl,by rw [neg_one_mul,abs_of_nonpos h,neg_neg]⟩
  have he (τ : ℝ) (ht : Side τ) :=
    side hσ ht (hu.2 x).1 (by positivity) hb hR hr (hh x) (hg x) |z| h
  apply abs_le'.mpr
  exact ⟨by simpa [hz] using he 1 (Or.inr rfl),by simpa [hz] using he (-1) (Or.inl rfl)⟩

theorem projected (hv : Calibrated v) (hf : Light F) :
    ∃ U, Light U ∧ Response v (Envelope.remainder v F) U := by
  obtain ⟨U,hU⟩ := Envelope.projected hv hf.pulse
  exact ⟨U,response hv (hf.remainder hv).fast hU,hU⟩


end Corner.Falloff
