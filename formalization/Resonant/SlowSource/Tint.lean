module
public import Resonant.SlowSource.Base

@[expose] public noncomputable section
namespace Corner.SlowSource
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Quartic
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {f g w u e : Wave} {a b x y h c r t C A B ε δ ρ η γ z : ℝ} {n m j i k l : ℕ}
  {S : Scale} {σ τ : Bool} {α β : ℂ}
open Strip
open Rungs (Ground weight_nn)
open Words (cell comm slope)
variable {I J : Axis} {F G : Strip.Field} {q s D : ℝ} {p : Plane}
open SlowEnergy (angle size speed root_pos size_nn wave_le vertical)
open SlowEnergy renaming root → tenth
open Orbit
variable {φ : Orbit.Plane → ℂ}
open Away (Regime)
variable {ι : Type} {R : Regime ι} {X Y Z : ι → ℝ} {d e₁ e₂ : ℤ} {U V W : ι → Wave} {N : ι → ℕ}
open SlowSup GroundSlice SmallBand
open GroundBand (margin margin_pos)
open SlowEnergy (Thin price price_nn)
open SlowProject
open Carrier (Radial Circular forcingLine)
variable {F₀ G₀ : Line} {a₀ a₁ : ℝ → ℂ} {D₀ D₁ : ι → ℝ → ℂ} {P Q : ι → Wave}

lemma tint_dx (hu : rapidWave u) (ha : Circular a₀) :
    dx (u * Meridian.angular a₀) =
      dx u * Meridian.angular a₀ + u * Meridian.angular (deriv a₀) := by
  funext z x
  exact ((has_dx hu z x).mul (ha.diff x).hasDerivAt).deriv

lemma tint (hu : Angular R d U) (ha : Circular a₀) :
    Angular R d (fun i => U i * Meridian.angular a₀) := by
  intro n
  induction n generalizing d U a₀ with
  | zero =>
    obtain ⟨C,hC,hb⟩ := ha.bound
    rw [Nat.cast_zero,mul_zero,sub_zero]
    refine ⟨hu.base.rapid.mono fun _ hi => Ripple.tint hi ha,
      (hu.base.norm.scale hC.le).mono (fun _ => wave_nonneg _) ?_⟩
    filter_upwards [hu.base.rapid] with i hi
    refine Carrier.monotone_norm (Ripple.tint hi ha) hi ?_
    intro z x
    rw [angle,Function.iterate_zero_apply,Pi.mul_apply,Pi.mul_apply,norm_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _)
  | succ n ih =>
    have hl := ih hu.step ha
    have hr := ih hu ha.first
    refine ((hl.lower (e₁ := d-6*((n+1:ℕ):ℤ)) (by omega)).add
      (hr.lower (by omega))).congr ?_
    filter_upwards [hu.base.rapid] with i hi
    simp only [angle,Function.iterate_succ_apply,tint_dx hi ha,
      CubicDecay.iterate_add (Ripple.tint (dx_rapid hi) ha) (Ripple.tint hi ha.first)]

theorem base_angular (H : Estimates v S M) (hu : Input R v M N U) (σ : Bool) :
    Angular R (-3) (fun i => tensor (forcingLine v) (amp σ S M (U i))) := by
  obtain ⟨_,hg⟩ := H.ground
  have hp := projected H hu
  have he := (partner_profile hp σ).angular.mul hp.angular.base.rapid hp.uniform
  have ht := tint he (Carrier.nzero H.smooth)
  have hb (f : Wave) : Carrier.base M f = f * Meridian.angular (Carrier.weight M) :=
    funext fun z => funext fun x => mul_comm _ _
  simp only [← main_eq hg,hb]
  exact ht

end Corner.SlowSource
