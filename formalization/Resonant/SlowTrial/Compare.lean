module
public import Resonant.SlowTrial.Response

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

lemma first_difference (hf : rapidWave f) (hg : rapidWave g) (hw : rapidWave w) :
    bracket (f-g) w = bracket f w - bracket g w := by
  rw [← bracket_conj hw (sub_rapid hf hg),bracket_sub hw hf hg,map_sub,
    bracket_conj hw hf,bracket_conj hw hg]

lemma compare (hv : Calibrated v) (hd : Strip.Valid M h) (hs : S.L.potential = v.lower)
    (hf : rapidWave f) (hg : rapidWave g) (hw : rapidWave w)
    (he : Carrier.Strong v M h (output σ v M h g w) w)
    (hi : CInverse v M h (degree σ m) f u) (hb : bracket f u = (b:ℂ)) :
    (b : ℂ) - bracket g w =
      (bracket u (f-g) + bracket (f-g) w) -
        ((bracket u ((offset σ v h m:ℂ) • w) + bracket u (curvature M h w)) +
          SlowEnergy.change S M h 0 u w) := by
  have D := (hd.bound S).data hs (degree σ m)
  have ht := form_eq hv hd hs hg hw hi.1 he m
  rw [← form_conj D hw hi.1,hi.2.1 w hw,bracket_conj hw hf] at ht
  rw [bracket_sub hi.1 hf hg,first_difference hf hg hw,← bracket_conj hf hi.1,hb,
    Complex.conj_ofReal]
  linear_combination -ht

variable {A₀ A₁ A₂ : ι → ℂ}

lemma plus (h₁ : SlowSup.Bound R d (fun i => ‖A₀ i‖))
    (h₂ : SlowSup.Bound R d (fun i => ‖A₁ i‖)) :
    SlowSup.Bound R d (fun i => ‖A₀ i + A₁ i‖) :=
  (h₁.add h₂).mono (fun _ => norm_nonneg _) (Eventually.of_forall fun _ => norm_add_le ..)

lemma minus (h₁ : SlowSup.Bound R d (fun i => ‖A₀ i‖))
    (h₂ : SlowSup.Bound R d (fun i => ‖A₁ i‖)) :
    SlowSup.Bound R d (fun i => ‖A₀ i - A₁ i‖) :=
  (h₁.add h₂).mono (fun _ => norm_nonneg _) (Eventually.of_forall fun _ => norm_sub_le ..)

lemma compare_cost (H : Estimates v S M) (hc : ∀ᶠ i in R.l,
      |SlowSpan.center v (R.h i) (N i)| ≤ R.h i / 2)
    (hu : Controlled R (-3) U) (hf : Controlled R (-3) P)
    (hg : Controlled R (-3) Q) (hw : Angular R (-3) W)
    (hd : Controlled R 6 (fun i => P i - Q i))
    (hs : SlowSup.Bound R (-3) (fun i => size S M (R.h i) (W i)))
    (he : ∀ᶠ i in R.l, Carrier.Strong v M (R.h i) (output σ v M (R.h i) (Q i) (W i)) (W i))
    (hi : ∀ᶠ i in R.l, CInverse v M (R.h i) (degree σ (N i)) (P i) (U i))
    (hb : ∀ᶠ i in R.l, bracket (P i) (U i) = (B₀ i:ℂ)) :
    SlowSup.Bound R 2 (fun i => ‖(B₀ i:ℂ) - bracket (Q i) (W i)‖) := by
  obtain ⟨_,hG⟩ := H.ground
  have ht := inverse_size H hu hf hi
  have hp := change_cost H hu.rapid hw.base.rapid ht hs (d := 2)
  have hm := hu.pair (scaled hw.base (offset_cost σ hc) (d := 7)) (d := 2)
  have hr := hu.pair (curvature_cost M hw) (d := 2)
  refine (minus (plus (hu.pair hd (d := 2)) (hd.pair hw.base (d := 2)))
    (plus (plus hm hr) hp)).congr ?_
  filter_upwards [R.down.eventually (Strip.valid H.smooth),hf.rapid,hg.rapid,
    hw.base.rapid,he,hi,hb] with i h₁ h₂ h₃ h₄ h₅ h₆ h₇
  exact congrArg _ (compare H.cal h₁ hG.potential h₂ h₃ h₄ h₅ h₆ h₇)

end Corner.SlowTrial
