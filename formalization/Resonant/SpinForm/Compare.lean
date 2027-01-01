module
public import Resonant.SpinForm.Patch

@[expose] public noncomputable section
namespace Corner.SpinForm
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
open SpinMoment (lag Stable)
open ShapeStrip (Block)
open Rayleigh (energy)
open PoleSource (Control)
open SpinCenter (band)
variable {P : Revolution} {G : Block v P} {x y z s : ℝ}

lemma ratios (hh : h ∈ Ioo (0:ℝ) (1/4)) (ht : t ∈ band h) :
    h^2 ≤ 2*t^2 ∧ t^2 ≤ 2*h^2 := by
  have hp : 3*h/4 ≤ t := by nlinarith [ht.1,hh.1,hh.2]
  have hq : t ≤ 5*h/4 := by nlinarith [ht.2,hh.1,hh.2]
  have h₀ := hh.1
  constructor
  · nlinarith [pow_le_pow_left₀ (by positivity) hp 2]
  nlinarith [pow_le_pow_left₀ ((by positivity : 0 ≤ 3*h/4).trans hp) hq 2]

lemma subset (ht : t ∈ band h) : uIcc h t ⊆ band h :=
  uIcc_subset_Icc (SpinCenter.inside h) ht

lemma lower (hh : h ∈ Ioo (0:ℝ) (1/4)) (ht : t ∈ band h) :
    h/2 ≤ t := (SpinCenter.small ⟨hh.1,by linarith [hh.2]⟩ ht).1.le

lemma change {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f : ℝ → Z} (hh : h ∈ Ioo (0:ℝ) (1/4)) (ht : t ∈ band h) (ha : 0 ≤ A)
    (he : ∀ y ∈ band h, ∃ d, HasDerivAt (fun s => f (y*Real.exp s)) d 0 ∧ ‖d‖ ≤ A) :
    ‖f t - f h‖ ≤ 2*A * |lag h t| := by
  have hp := hh.1
  apply (PoleSource.segment (f := f) ha (half_pos hp)
    (fun _ hy => lower hh (subset ht hy)) (fun _ hy => he _ (subset ht hy))).trans_eq
  rw [lag,abs_div,abs_of_pos hp]
  field_simp

lemma move (hh : h ∈ Ioo (0:ℝ) (1/4)) (ht : t ∈ band h)
    (he : ∀ y ∈ band h, Patch S M y) (u : graph S.A) :
    |energy (Strip.patch S M t) u - energy (Strip.patch S M h) u| ≤
      2 * |lag h t| * Rungs.weight M h u := by
  rw [mul_right_comm,← Real.norm_eq_abs]
  apply change (f := fun y => energy (Strip.patch S M y) u) hh ht (Rungs.weight_nn ..)
  intro y hy
  obtain ⟨d,hd,hl⟩ := (he y hy u).2
  have hq : (y*M.ρ)^2 ≤ 2*(h*M.ρ)^2 := by
    rw [mul_pow,mul_pow,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (ratios hh hy).2 (sq_nonneg _)
  exact ⟨d,hd,hl.trans (by linarith only [PoleForm.weight_le M M h y hq u])⟩

end Corner.SpinForm
