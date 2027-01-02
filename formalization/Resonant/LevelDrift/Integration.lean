module
public import Resonant.SpatialJet.Plane

@[expose] public noncomputable section
namespace Corner.LevelDrift
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Crossing Meridian
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {f g w : Wave} {a b x y h c r t C A B ε δ ρ η : ℝ} {n m j i : ℕ}
variable {S : Scale} {P : Strip.Bound S M h} {u : Wave} {l k : ℕ}
open Centers
variable {σ τ : Bool}
variable {p q : ℝ} {s : ℂ}
variable {e d ξ ζ : Wave} {α β γ μ : ℂ}

variable {H T U E : ℝ}

open Away
variable {ι : Type} {R : Regime ι} {τ₁ μ₁ : ι → ℝ} {n₁ m₁ : ι → ℕ} {σ₁ : ι → Bool}
  {F : Line}

lemma log_ac (ha : a ∈ Ioo 0 ε) (hb : b ∈ Ioo 0 ε) (hab : a ≤ b) (C : ℝ) :
    AbsolutelyContinuousOnInterval (fun x => C * Real.log x) a b :=
  ac_sub (ContDiffOn.locallyLipschitzOn (convex_Ioo _ _)
    (contDiffOn_const.mul (contDiffOn_id.log (fun _ hx => hx.1.ne')))) ha hb hab

lemma log_deriv (C : ℝ) (hx : 0 < x) :
    deriv (fun t => C * Real.log t) x = C*x⁻¹ :=
  ((Real.hasDerivAt_log hx.ne').const_mul C).deriv

lemma increment (hf : LocallyLipschitzOn (Ioo 0 ε) F) (ha : a ∈ Ioo 0 ε)
    (hb : b ∈ Ioo 0 ε) (hab : a ≤ b)
    (hs : ∀ᵐ x ∂volume.restrict (Icc a b), |x*deriv F x - A| ≤ δ) :
    |F b - F a - A*(Real.log b-Real.log a)| ≤ δ*|Real.log b-Real.log a| := by
  have he := ac_sub hf ha hb hab
  have hd := log_ac ha hb hab (A-δ)
  have hu := log_ac ha hb hab (A+δ)
  have hl := intervalIntegral.integral_mono_ae_restrict hab hd.intervalIntegrable_deriv
    he.intervalIntegrable_deriv (by
      filter_upwards [hs,ae_restrict_mem measurableSet_Icc] with x hx hi
      have hp := ha.1.trans_le hi.1
      rw [log_deriv _ hp,← div_eq_mul_inv,div_le_iff₀ hp]
      linarith [(abs_le.mp hx).1])
  have hr := intervalIntegral.integral_mono_ae_restrict hab he.intervalIntegrable_deriv
    hu.intervalIntegrable_deriv (by
      filter_upwards [hs,ae_restrict_mem measurableSet_Icc] with x hx hi
      have hp := ha.1.trans_le hi.1
      rw [log_deriv _ hp,← div_eq_mul_inv,le_div_iff₀ hp]
      linarith [(abs_le.mp hx).2])
  rw [hd.integral_deriv_eq_sub,he.integral_deriv_eq_sub] at hl
  rw [he.integral_deriv_eq_sub,hu.integral_deriv_eq_sub] at hr
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log ha.1 hab)),abs_le]
  constructor <;> linarith

lemma difference (hf : LocallyLipschitzOn (Ioo 0 ε) F) (ha : a ∈ Ioo 0 ε)
    (hb : b ∈ Ioo 0 ε)
    (hs : ∀ᵐ x ∂volume.restrict (uIcc a b), |x*deriv F x - A| ≤ δ) :
    |F b - F a - A*(Real.log b-Real.log a)| ≤ δ*|Real.log b-Real.log a| := by
  rcases le_total a b with hab|hab
  · rw [uIcc_of_le hab] at hs
    exact increment hf ha hb hab hs
  rw [uIcc_of_ge hab] at hs
  have hh := increment hf hb ha hab hs
  rw [abs_sub_comm (Real.log a) (Real.log b)] at hh
  rw [← abs_neg,show -(F b - F a - A*(Real.log b-Real.log a)) =
    F a - F b - A*(Real.log a-Real.log b) by ring]
  exact hh

end Corner.LevelDrift
