module
public import Resonant.Prescription.Accuracy

@[expose] public noncomputable section
namespace Corner.Prescription
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 550000
open scoped ContDiff
open MeasureTheory TopologicalSpace Turning
open scoped RealInnerProductSpace
variable {N : ℕ} {d : Data N} {D : Set (E N)} {p : Pulses N}
  {i j n k M : ℕ} {a b c ρ r s t x y z H δ η ε L A B R T K θ σ : ℝ}
  {v : Normal} {U V : Family N} {f g m w : Line} {χ : ScalarChart N} {P : Chart N}
  {ι : Type} {l : Filter ι}


abbrev coefficient (χ : ScalarChart N) (c η δ : ℝ) := coeff χ.normalized c η δ

def multiplier (χ : ScalarChart N) (c η δ t : ℝ) :=
  Real.sqrt (χ.s t) * Real.sqrt (coefficient χ c η δ t)

def chart (χ : ScalarChart N) (F : ℝ → ℂ → ℂ) (R c η δ : ℝ) : Chart N :=
  ⟨fun t x => χ.u t (multiplier χ c η δ t * x),mid R F χ.m,coefficient χ c η δ⟩

structure Scale (χ : ScalarChart N) (r a c η δ ε : ℝ) : Prop where
  schedule : Schedule r c η δ
  speed : 0 < a
  nonneg : 0 ≤ ε
  small : ε ≤ 1
  tight : ε < a^2
  curved : Curved χ.normalized r a ε
  targets : Encoded χ.normalized a c η δ
  regular : ∀ t : ℝ, |t| ≤ r → ContDiffAt ℝ ∞ χ.s t ∧ 0 < χ.s t ∧ |χ.s t - 1| ≤ ε

namespace Scale
variable (h : Scale χ r a c η δ ε)
include h

lemma fact : Factored χ.normalized r a c η δ ε := factor h.curved h.schedule h.targets

lemma pos (ht : |t| ≤ r) : 0 < coefficient χ c η δ t := by
  unfold coefficient
  linarith only [h.tight,h.nonneg,(abs_le.mp (h.fact.approx t ht)).1]

lemma mpos (ht : |t| ≤ r) : 0 < multiplier χ c η δ t :=
  mul_pos (Real.sqrt_pos.mpr (h.regular _ ht).2.1) (Real.sqrt_pos.mpr (h.pos ht))

lemma smooth (ht : |t| ≤ r) : ContDiffAt ℝ ∞ (multiplier χ c η δ) t :=
  ((h.regular t ht).1.sqrt (h.regular t ht).2.1.ne').mul
    ((h.fact.smooth t ht).sqrt (h.pos ht).ne')

lemma square (ht : |t| ≤ r) :
    -χ.m t = multiplier χ c η δ t ^ 2 * rad c η δ t := by
  have hs := (h.regular _ ht).2.1
  rw [multiplier,mul_pow,Real.sq_sqrt hs.le,Real.sq_sqrt (h.pos ht).le,mul_assoc,
    coefficient,← h.fact.equation,ScalarChart.normalized]
  field_simp

lemma root_iff (ht : |t| ≤ r) :
    (multiplier χ c η δ t * x)^2 = -χ.m t ↔ root c η δ t x := by
  rw [mul_pow,h.square ht,root,mul_right_inj' (pow_ne_zero _ (h.mpos ht).ne')]

lemma error (ht : |t| ≤ r) : |multiplier χ c η δ t - a| ≤ loss a * ε :=
  sqrt_error h.speed (h.regular _ ht).2.1 (h.pos ht) (h.regular _ ht).2.2 h.small
    (h.fact.approx t ht)

end Scale

end Corner.Prescription
