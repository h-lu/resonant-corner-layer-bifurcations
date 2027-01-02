module
public import Resonant.SpinMoment.Stable

@[expose] public noncomputable section
namespace Corner.SpinMoment
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Meridian Strip
open ModeCut (normE normE_sq)
open ModeProduct (solve moment)
open PoleSource (Pair Sources)
open PoleForm (Coercive cost cost_pos Difference)
open PoleInverse (Solution)
open Quartic (Gap Allowed)
open Away (Regime)
open SpinZero (Hit)
open SpinCenter (Anchor)
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {h t a b c ε C K T δ ρ A B r : ℝ} {n m j : ℕ} {σ τ : Bool} {α β : ℂ}
  {S : Scale} {u w : graph S.A} {f g : Wave} {Q : Op S}
  {ι : Type} {R : Regime ι} {N D : ι → ℕ} {W : ι → ℝ}
open SlowSource (rhs partner)
open PoleGap (degree)
open SpinCenter (Values)
variable {ξ ζ : Wave}

def lag (h t : ℝ) := (t-h)/h

lemma spend (G : Anchor R L N D W) (ha : 0 < a) (K : ℝ) :
    ∀ᶠ i in R.l, a * |lag (R.h i) (W i)| ≤ R.h i^16 * R.h i ^ K := by
  have hh := R.zero.const_mul a
  rw [mul_zero] at hh
  filter_upwards [G.flat (K+(18:ℕ)),R.pos,hh.eventually (ge_mem_nhds zero_lt_one)]
    with i hg hp he
  rw [Real.norm_eq_abs,Real.rpow_add hp,Real.rpow_natCast] at hg
  rw [lag,abs_div,abs_of_pos hp,← mul_div_assoc,div_le_iff₀ hp]
  refine (mul_le_mul_of_nonneg_left hg ha.le).trans ?_
  have hx := mul_le_mul_of_nonneg_right he (show 0 ≤ R.h i ^ K * R.h i ^ 17 by positivity)
  linarith only [hx]

def SourceAt (M : Cylinder) (ψ : Traveling) (n m : ℕ) (h t A : ℝ) : Prop :=
  rapidWave (ψ h n m) ∧ rapidWave (ψ t n m) ∧ ∀ α β : ℂ, ‖α‖ ≤ 1 → ‖β‖ ≤ 1 →
    ∀ τ, Sources (rhs τ M h (twoWave (ψ h n m) α β))
      (rhs τ M t (twoWave (ψ t n m) α β)) (lag h t) A

lemma close (G : Anchor R L N D W) (S : Scale)
    (ha : 0 < A) (hb : 0 < B)
    (hs : ∀ᶠ i in R.l, Stable S v M (D i) (R.h i) (W i) (lag (R.h i) (W i)) A B)
    (hf : ∀ᶠ i in R.l, SourceAt M ψ (N i) (D i) (R.h i) (W i) A) :
    SpinCenter.Close R v M ψ N D W := by
  intro K
  have hp := loss_pos S ha hb
  filter_upwards [hs,hf,R.pos,spend G (by positivity : 0 < 6*loss S A B) K]
    with i hi he hh hz α β hα hβ p q hp' hq
  exact le_of_mul_le_mul_left
    ((hi.quartic (he.2.2 α β hα hβ) (Quartic.two he.1 α β) (Quartic.two he.2.1 α β)
      hp' hq).trans hz) (by positivity)

end Corner.SpinMoment
