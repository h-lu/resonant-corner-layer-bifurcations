module
public import Resonant.SlowSource.Tint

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

def lineSize (F : Line) := Real.sqrt (∫ z, F z * F z)
def meanSize (a : ℝ → ℂ) := Real.sqrt (Carrier.pair a a).re

lemma norm_tensor (F : Line) (a : ℝ → ℂ) :
    waveNorm (tensor F a) = lineSize F * meanSize a := by
  have hp : 0 ≤ ∫ z, F z * F z := integral_nonneg fun _ => mul_self_nonneg _
  rw [waveNorm,Carrier.separated,Complex.re_ofReal_mul,Real.sqrt_mul hp]
  rfl

lemma positive_line (hv : Calibrated v) : 0 < lineSize (forcingLine v) := by
  have ht : Circular 1 := ⟨contDiff_const,fun _ => rfl⟩
  refine lt_of_le_of_ne (Real.sqrt_nonneg _) (fun h => ?_)
  have ha := norm_tensor (forcingLine v) 1
  rw [← h,zero_mul] at ha
  have he := norm_zero (Carrier.tensor_ok (Carrier.source_rapid hv) ht) ha
  have he' := congrFun (congrFun he 0) 0
  have hp := hv.2.2.2.2.2.2.2 0
  simp [tensor,forcingLine,axial,Meridian.angular,hp.ne'] at he'

lemma deriv_tensor (hD : ∀ᶠ i in R.l, Circular (D₀ i)) (F : Line) :
    ∀ᶠ i in R.l, dx (tensor F (D₀ i)) = tensor F (deriv (D₀ i)) :=
  hD.mono fun _ hi => Carrier.tensor_x _ hi

lemma shift_line (hv : Calibrated v) (hf : Radial F₀) (hD : ∀ᶠ i in R.l, Circular (D₀ i))
    (hu : Angular R d (fun i => tensor (forcingLine v) (D₀ i))) :
    Angular R d (fun i => tensor F₀ (D₀ i)) := by
  intro n
  induction n generalizing d D₀ with
  | zero =>
    have hp := positive_line hv
    have he : 0 ≤ lineSize F₀ / lineSize (forcingLine v) :=
      div_nonneg (Real.sqrt_nonneg _) hp.le
    rw [Nat.cast_zero,mul_zero,sub_zero]
    refine ⟨hD.mono fun _ hi => Carrier.tensor_ok hf hi,
      (hu.base.norm.scale he).congr (Eventually.of_forall fun i => ?_)⟩
    rw [angle,Function.iterate_zero_apply,norm_tensor,norm_tensor,← mul_assoc,
      div_mul_cancel₀ _ hp.ne']
  | succ n ih =>
    have hs : Angular R (d-6) (fun i => tensor (forcingLine v) (deriv (D₀ i))) :=
      fun k => (hu.step k).congr ((deriv_tensor hD _).mono fun _ hi => congrArg _ hi.symm)
    have ht := ih (hD.mono fun _ hi => hi.first) hs
    refine (ht.lower (e₁ := d-6*((n+1:ℕ):ℤ)) (by omega)).congr ?_
    filter_upwards [deriv_tensor hD F₀] with i hi
    rw [angle,Function.iterate_succ_apply,hi]
    rfl

theorem angular (H : Estimates v S M) (hu : Input R v M N U) (σ : Bool)
    (hf : Radial F₀) :
    Angular R (-3) (fun i => tensor F₀ (amp σ S M (U i))) :=
  shift_line H.cal hf (hu.rapid.mono fun _ hi => circular_amp σ S H.smooth hi)
    (base_angular H hu σ)

end Corner.SlowSource
