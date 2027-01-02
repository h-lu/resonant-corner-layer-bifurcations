module
public import Resonant.SlowTrial.Compare

@[expose] public noncomputable section
namespace Corner.SlowTrial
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
open SlowSource
open Carrier (Response)
variable {m₀ : ι → ℕ} {p₀ : ℝ} {B₀ : ι → ℝ}

theorem accuracy (H : Estimates v S M) (hu : Input R v M N U)
    (hc : ∀ᶠ i in R.l, |SlowSpan.center v (R.h i) (N i)| ≤ R.h i / 2)
    (hr : Response v (shift σ) p₀ F₀)
    (hw : Controlled R (-3) W)
    (hi : ∀ᶠ i in R.l, CInverse v M (R.h i) (degree σ (N i))
      (rhs σ M (R.h i) (U i)) (W i))
    (hb : ∀ᶠ i in R.l, bracket (rhs σ M (R.h i) (U i)) (W i) = (B₀ i:ℂ)) :
    SlowSup.Bound R 2 (fun i =>
      |B₀ i - p₀ * SlowMass.density M (amplitude S (U i))|) := by
  have ht := SlowSource.angular H hu σ hr.radial
  have he := compare_cost H hc hw (SlowSource.sources H hu σ).base (base_angular H hu σ).base ht
    (replacement H hu σ) (model_size H hu hr)
    (hu.rapid.mono fun i hh => strong hr (circular_amp σ S H.smooth hh) M _) hi hb
  refine he.congr (Eventually.of_forall fun i => ?_)
  change _ = ‖(B₀ i:ℂ) - bracket (model σ S M (forcingLine v) (U i))
    (model σ S M F₀ (U i))‖
  rw [model_pair hr,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]

theorem limit (H : Estimates v S M) (hu : Input R v M N U)
    (hc : ∀ᶠ i in R.l, |SlowSpan.center v (R.h i) (N i)| ≤ R.h i / 2)
    (hp : ResolventMoment v (shift σ) p₀) (hw : Controlled R (-3) W)
    (hi : ∀ᶠ i in R.l, CInverse v M (R.h i) (degree σ (N i))
      (rhs σ M (R.h i) (U i)) (W i))
    (hb : ∀ᶠ i in R.l, bracket (rhs σ M (R.h i) (U i)) (W i) = (B₀ i:ℂ)) :
    Tendsto (fun i => |B₀ i - p₀ * SlowMass.density M (amplitude S (U i))|) R.l (𝓝 0) := by
  obtain ⟨_,hr⟩ := Carrier.response H.cal
    (show 0 ≤ shift σ by cases σ <;> norm_num [shift])
    (show shift σ ≠ 1 by cases σ <;> norm_num [shift]) hp
  exact (accuracy H hu hc hr hw hi hb).tends

end Corner.SlowTrial
