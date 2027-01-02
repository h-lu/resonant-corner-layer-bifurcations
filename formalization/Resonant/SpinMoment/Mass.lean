module
public import Resonant.SpinCenter.Link
public import Resonant.PoleOrder.Identity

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

def bound (S : Scale) (A : ℝ) := (cost S + 1) * Real.sqrt period * A

lemma bound_pos (S : Scale) (ha : 0 < A) : 0 < bound S A := by
  have h₁ := cost_pos S
  have h₂ := Meridian.positive
  unfold bound
  positivity

lemma mass (hv : Calibrated v) (hd : Strip.Valid M h) (hh : h ≤ 1)
    (hc : Coercive S M h) (hz : Gap v M h m) (hu : Solution v M h m f u)
    (hf : waveNorm f ≤ A) : h^8 * normE M h u ≤ bound S A := by
  have he := hz.bound hv hd hu.rapid ⟨hu.solved.1,hu.solved.2.1⟩
  have hl := PoleForm.energy_le hc hu.eq
  have hp := Real.sqrt_pos.mpr Meridian.positive
  have hk := cost_pos S
  rw [hu.magnitude,PoleInverse.norm_rep (read (Meridian.mem hu.rapid))] at hl
  have hg := mul_le_of_le_one_left (Quartic.wave_nonneg f)
    (pow_le_one₀ hd.hp.le hh (n := 8))
  apply (mul_le_mul_of_nonneg_left hl (show 0 ≤ h^8 by positivity)).trans
  unfold bound
  linarith only [mul_le_mul_of_nonneg_left (he.trans hf) (mul_pos hk hp).le,
    mul_le_mul_of_nonneg_left (hg.trans hf) hp.le]

lemma convert_norm (he : h^2 ≤ 2*t^2) (w : graph S.A) : normE M h w ≤ 2*normE M t w := by
  have hh : (h*M.ρ)^2 ≤ 2*(t*M.ρ)^2 := by
    rw [mul_pow,mul_pow,← mul_assoc]
    exact mul_le_mul_of_nonneg_right he (sq_nonneg _)
  apply le_of_sq_le_sq _ (mul_nonneg zero_le_two (ModeCut.nn ..))
  rw [mul_pow,normE_sq,normE_sq]
  linarith only [PoleForm.weight_le M M t h hh w,Rungs.weight_nn M t w]

lemma transfer_norm (he : h^2 ≤ 2*t^2) (hu : t^8 * normE M t w ≤ A) :
    h^8 * normE M h w ≤ 32*A := by
  have hi : h^8 ≤ 16*t^8 := by
    convert pow_le_pow_left₀ (sq_nonneg _) he 4 using 1 <;> ring
  apply (mul_le_mul hi (convert_norm he w) (ModeCut.nn ..) (by positivity)).trans
  linarith only [hu]

end Corner.SpinMoment
