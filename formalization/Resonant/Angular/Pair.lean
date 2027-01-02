module
public import Resonant.GauntCalc.Result

@[expose] public noncomputable section
namespace Corner.Angular
open Set Filter Topology Metric MeasureTheory
open scoped Classical ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 300000
variable {N l k n : ℕ} {v : Normal} {d e : Data N} {x y z : E N} {p q : Field N}
  {U R V : Family N} {a b c h r s t L A I : ℝ} {χ : Line} {H : ℕ → ℝ}
open Harmonic ShellPolar
variable {w : E N} {m i j : ℕ} {F G : Field N}

open Flatten Shell
variable {f u : Field N}

def br (p q : Field N) : ℝ := avg (p*q)

lemma br_comm (p q : Field N) : br p q = br q p := by rw [br,br,mul_comm]

lemma br_smul (p q : Field N) (c : ℝ) : br (c • p) q = c * br p q := by
  simp only [br,avg,Pi.mul_def,Pi.smul_apply,smul_eq_mul,mul_assoc,integral_const_mul]

lemma br_smul' (p q : Field N) (c : ℝ) : br p (c • q) = c * br p q := by
  rw [br_comm,br_smul,br_comm]

lemma integrable (hN : 2 ≤ N) (hp : Continuous p) :
    IntegrableOn p (sphere N) (area N) := by
  have := ShellPolar.finite hN
  have hh := hp.continuousOn.integrableOn_compact (μ := (area N).restrict (sphere N)) compact
  rwa [IntegrableOn,Measure.restrict_restrict_of_subset Subset.rfl] at hh

lemma br_add (hN : 2 ≤ N) (hp : Continuous p) (hq : Continuous q) (hf : Continuous f) :
    br (p+q) f = br p f + br q f := by
  rw [br,add_mul,avg,br,br,avg,avg,Pi.add_def,integral_add (integrable hN (hp.mul hf))
    (integrable hN (hq.mul hf))]

lemma br_sub (hN : 2 ≤ N) (hp : Continuous p) (hq : Continuous q) (hf : Continuous f) :
    br (p-q) f = br p f - br q f := by
  rw [br,sub_mul,avg,br,br,avg,avg,Pi.sub_def,integral_sub (integrable hN (hp.mul hf))
    (integrable hN (hq.mul hf))]

lemma br_nonneg (p : Field N) : 0 ≤ br p p :=
  integral_nonneg (fun x => mul_self_nonneg (p x))

lemma br_congr (p q f : Field N) (he : EqOn p q (sphere N)) : br p f = br q f := by
  apply setIntegral_congr_fun measurable
  exact fun x hx => congrArg (· * f x) (he hx)

lemma br_zero (p : Field N) : br 0 p = 0 := by simp [br,avg]

lemma br_cauchy (hN : 2 ≤ N) (hp : Continuous p) (hq : Continuous q) :
    br p q ^ 2 ≤ br p p * br q q := by
  have aux (a b : ℝ) : 0 ≤ a^2 * br p p - 2*a*b * br p q + b^2 * br q q := by
    have h := br_nonneg (a • p - b • q)
    have h₁ : Continuous (a • p) := continuous_const.smul hp
    have h₂ : Continuous (b • q) := continuous_const.smul hq
    rw [br_sub hN h₁ h₂ (h₁.sub h₂),br_comm,br_comm (b • q),br_sub hN h₁ h₂ h₁,
      br_sub hN h₁ h₂ h₂,br_smul,br_smul,br_smul,br_smul,br_smul',br_smul',
      br_smul',br_smul',br_comm q] at h
    linear_combination h
  rcases (br_nonneg p).eq_or_lt with he|he
  · have h := aux (br p q * (br q q + 1)) (br p q ^ 2)
    rw [← he] at h ⊢
    by_contra! hn
    have hn' : 0 < (br p q)^4 := by rw [show (4:ℕ) = 2*2 from rfl,pow_mul]; nlinarith
    have hpos := mul_pos hn' (show 0 < br q q + 2 by linarith [br_nonneg q])
    linarith only [hpos,h]
  apply le_of_mul_le_mul_left _ he
  linear_combination aux (br p q) (br p p)


end Corner.Angular
