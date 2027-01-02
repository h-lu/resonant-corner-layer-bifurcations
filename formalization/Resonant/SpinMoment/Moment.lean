module
public import Resonant.SpinMoment.Mass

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

lemma identity (hd : Strip.Valid M h) (hu : Solution v M h m f u)
    (hw : Solution v M t m g w) :
    period * (moment v M t m g - moment v M h m f) =
      (⟪J S.A (u+w),rep g-rep f⟫_ℂ).re -
      (⟪u,(operator S M t m - operator S M h m) w⟫_ℂ).re := by
  have h₁ := congrArg Complex.re (hw.eq u)
  have h₂ := congrArg Complex.re (hu.eq w)
  rw [PoleForm.symm (hd.symm S m)] at h₂
  simp only [map_add,sub_apply,inner_add_left,inner_sub_right,Complex.add_re,Complex.sub_re]
  rw [hu.pairing,hw.pairing,← h₁,← h₂]
  ring

def loss (S : Scale) (A B : ℝ) :=
  (Real.sqrt period*A * (33*bound S A) + B * bound S A * (32*bound S A))/period

lemma loss_pos (S : Scale) (ha : 0 < A) (hb : 0 < B) : 0 < loss S A B := by
  have hu := bound_pos S ha
  have hp := Meridian.positive
  unfold loss
  positivity

lemma moment_diff (hd : Strip.Valid M h) (hh : h ≤ 1)
    (ha : 0 < A) (hb : 0 < B)
    (hu : Solution v M h m f u) (hw : Solution v M t m g w)
    (hf : Sources f g δ A)
    (hq : Difference M h (operator S M t m - operator S M h m) δ B)
    (hl : h^8 * normE M h u ≤ bound S A) (hr : h^8 * normE M h w ≤ 32*bound S A) :
    h^16 * |moment v M t m g - moment v M h m f| ≤ loss S A B * |δ| := by
  have hp := Meridian.positive
  have ht : h^16 * normE M h (u+w) ≤ 33*bound S A := by
    have him : h^16 ≤ h^8 := pow_le_pow_of_le_one hd.hp.le hh (by decide)
    refine (mul_le_mul him (PoleForm.triangle _ _ _ _) (ModeCut.nn ..) (by positivity)).trans ?_
    linarith only [hl,hr]
  have he := (abs_sub _ _).trans
    (add_le_add (PoleInverse.source_bound (M := M) (h := h) hf (u+w)) (hq u w))
  rw [← identity hd hu hw,abs_mul,abs_of_pos hp] at he
  rw [loss,div_mul_eq_mul_div,le_div_iff₀ hp,mul_right_comm, mul_comm _ period,mul_left_comm]
  have h₁ := mul_le_mul_of_nonneg_left ht
    (show 0 ≤ Real.sqrt period*A*|δ| by positivity)
  have h₂ := mul_le_mul_of_nonneg_left (mul_le_mul hl hr
    (mul_nonneg (by positivity) (ModeCut.nn ..)) (bound_pos S ha).le)
    (show 0 ≤ B*|δ| by positivity)
  linarith only [mul_le_mul_of_nonneg_left he (show 0 ≤ h^16 by positivity),h₁,h₂]

lemma difference (hs : S.L.potential = v.lower) (hv : Calibrated v)
    (hd : Strip.Valid M h) (hd' : Strip.Valid M t) (hh : h ≤ 1) (ht : t ≤ 1)
    (he : h^2 ≤ 2*t^2) (ha : 0 < A) (hb : 0 < B)
    (hl : Coercive S M h) (hr : Coercive S M t)
    (hx : Gap v M h m) (hy : Gap v M t m)
    (hf : Sources f g δ A)
    (hq : Difference M h (operator S M t m - operator S M h m) δ B) :
    h^16 * |moment v M t m g - moment v M h m f| ≤ loss S A B * |δ| := by
  have hu := PoleInverse.solution hs hv hd hx hf.left
  have hw := PoleInverse.solution hs hv hd' hy hf.right
  exact moment_diff hd hh ha hb hu hw hf hq (mass hv hd hh hl hx hu hf.first)
    (transfer_norm he (mass hv hd' ht hr hy hw hf.second))

end Corner.SpinMoment
