module
public import Resonant.Falloff.Data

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


lemma absorb (n : ℕ) (b z : ℝ) :
    Real.exp (-((b+1)*|z|)) * (1+|z|)^n ≤
      (Real.exp 1 * n.factorial) * Real.exp (-(b*|z|)) := by
  have hp : 0 < (n.factorial:ℝ) := by positivity
  have h₁ := (div_le_iff₀ hp).mp
    (Real.pow_div_factorial_le_exp (1+|z|) (show 0 ≤ 1+|z| by positivity) n)
  refine (mul_le_mul_of_nonneg_left h₁ (Real.exp_pos _).le).trans_eq ?_
  rw [← mul_assoc,← Real.exp_add,show -((b+1)*|z|)+(1+|z|) = 1 + -(b*|z|) by ring,
    Real.exp_add]
  ring

lemma Fast.weight (hf : Fast F) (n : ℕ) (b : ℝ) (hb : 0 < b) :
    ∃ C > 0, ∀ x z, (1+|z|)^n * |F x z| ≤ C * Real.exp (-(b*|z|)) := by
  obtain ⟨C,hC,h⟩ := hf (b+1) (by positivity)
  refine ⟨C*(Real.exp 1 * n.factorial),by positivity,fun x z => ?_⟩
  rw [mul_comm]
  refine (mul_le_mul_of_nonneg_right (h x z) (by positivity)).trans ?_
  rw [mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left (absorb n b z) hC.le

lemma Light.mul (hf : Light F) (hg : Symbolic l G) : Light (F*G) := by
  obtain ⟨n,D,hD,hg'⟩ := polynomial hg
  refine ⟨hf.pulse.mul hg,fun b hb => ?_⟩
  obtain ⟨C,hC,h⟩ := hf.fast.weight n b hb
  refine ⟨D*C,by positivity,fun x z => ?_⟩
  simp only [Pi.mul_apply,abs_mul]
  rw [mul_comm]
  refine (mul_le_mul_of_nonneg_right (hg' x z) (abs_nonneg _)).trans ?_
  rw [mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h x z) hD.le

lemma Light.times (hf : Light F) : Light (fun x z => z * F x z) := by
  rw [show (fun x z => z * F x z) = F * row id by funext x z; exact mul_comm _ _]
  exact hf.mul time_symbol

lemma Light.remainder (hf : Light F) (hv : Calibrated v) : Light (Envelope.remainder v F) :=
  hf.sub ((ground hv).scale (hf.pulse.moment (base hv)))


end Corner.Falloff
