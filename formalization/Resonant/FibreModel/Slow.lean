module
public import Resonant.FibreModel.Small
public import Resonant.SlowSpan.Target
public import Resonant.SlowSup.Sources
public import Resonant.SlowSource.Replacement
public import Resonant.SlowSource.Base
public import Resonant.SlowSource.Tint
public import Resonant.SlowSource.Radial

@[expose] public noncomputable section
set_option linter.concreteInstances false
variable [warp : Corner.FibreGauge.Warp]

-- Fibre-weighted version of Resonant.SlowSpan.Target
namespace Corner.SlowSpan
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Quartic
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {f g w u e : Wave} {a b x y h c r t C A B ε δ ρ η γ z : ℝ} {n m j i k l : ℕ}
  {S : Scale} {σ τ : Bool} {α β : ℂ}

def AxialPositive (v : Normal) (M : Cylinder) :=
  ∃ c > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ m, Allowed v M h m → |center v h m| ≤ h/2 →
    ∀ u ∈ sector v M h m, 2*(bracket u u).re = 1 →
      ∀ Q, AxialRealQuartic v M h m u Q → c ≤ Q
end Corner.SlowSpan

-- Fibre-weighted version of Resonant.SlowSup.Sources
namespace Corner.SlowSup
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
open CubicDecay (blend blend_step blend_bound)
variable {P : Strip.Field}

lemma Angular.axial_source (hu : Angular R d U) (hm : ModelSmooth M) :
    Angular R d (fun i => Carrier.axial_mult M (R.h i) (U i)) := by
  have he := with_symbol hm (Band.axial_src_smooth (Strip.frame hm))
    ((R.down.eventually (Strip.valid hm)).mono fun _ hi => CubicDecay.axial_multiplier hi) hu
  simp only [Strip.asWave,CubicDecay.axial_value,Pi.mul_def] at he
  exact he

lemma axial_sourceK_eq (M : Cylinder) (h : ℝ) (u : Wave) :
    axial_sourceK M h u = Carrier.axial_mult M h (u * star u) := by
  funext z x
  simp only [axial_sourceK,Carrier.axial_mult,Pi.mul_apply,Pi.star_apply,mul_assoc]

lemma axial_sourceW_eq (M : Cylinder) (h : ℝ) (u : Wave) :
    axial_sourceW M h u = Carrier.axial_mult M h (u * u) := by
  funext z x
  simp only [axial_sourceW,Carrier.axial_mult,Pi.mul_apply,sq]

theorem Estimates.axial_sources (H : Estimates v S M) (hu : Input R v M N U) :
    Angular R (-3) (fun i => axial_sourceK M (R.h i) (U i)) ∧
    Angular R (-3) (fun i => axial_sourceW M (R.h i) (U i)) := by
  simp only [axial_sourceK_eq,axial_sourceW_eq]
  have ha := H.angular hu
  have hp := H.uniform hu
  exact ⟨(ha.conjugate.mul hu.rapid hp).axial_source H.smooth,(ha.mul hu.rapid hp).axial_source H.smooth⟩
end Corner.SlowSup

-- Fibre-weighted version of Resonant.SlowSource.Replacement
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
open Carrier (Radial Circular forcingLine weight)
variable {F₀ G₀ : Line} {a₀ a₁ : ℝ → ℂ} {D₀ D₁ : ι → ℝ → ℂ} {P Q : ι → Wave}

lemma axial_difference (hm : ModelSmooth M) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ z x, |FibreMultiplier.value M h z x-FibreMultiplier.leading M x| ≤ tenth h^9 := by
  obtain ⟨C,hC,hb⟩ := Band.axial_mult_uniform hm
  filter_upwards [hb,SlowEnergy.small,(SlowField.suppress 2 C).eventually
    (ge_mem_nhds one_pos)] with h he hs ht z x
  refine (he z x).trans ?_
  calc
    _ = tenth h^9 * (tenth h * (C * (1+2*Rlog h)^2)) := by
      rw [Trial.rate,Trial.width,← mul_assoc (tenth h^9),← pow_succ,hs.2.2.1]
      ring
    _ ≤ _ := mul_le_of_le_one_right (pow_nonneg hs.1.le _) ht

lemma axial_mult_error (hm : ModelSmooth M) (hu : Controlled R d U) :
    Controlled R (9+d) (fun i => Carrier.axial_mult M (R.h i) (U i) - Carrier.axial_base M (U i)) := by
  have hr := R.down.eventually (Strip.valid hm)
  have hh : ∀ᶠ i in R.l, rapidWave (Carrier.axial_mult M (R.h i) (U i) - Carrier.axial_base M (U i)) :=
    (hr.and hu.rapid).mono fun _ hi => sub_rapid (hi.1.axial_mult_rapid hi.2) (hi.1.axial_nzero_mul hi.2)
  refine ⟨hh,((SlowSup.Bound.pow R 9).mul hu.norm).mono (fun _ => wave_nonneg _) ?_⟩
  filter_upwards [hh,hu.rapid,R.down.eventually (axial_difference hm)] with i hi hj hk
  refine Carrier.monotone_norm hi hj ?_
  intro z x
  simp only [Pi.sub_apply,Carrier.axial_mult,Carrier.axial_base,Carrier.axial_weight,← sub_mul,
    ← Complex.ofReal_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hk _ _) (norm_nonneg _)

lemma axial_mult (hm : ModelSmooth M) (hu : Controlled R d U) :
    Controlled R d (fun i => Carrier.axial_mult M (R.h i) (U i)) := by
  obtain ⟨C,hC,hb⟩ := CubicDecay.blend_bound hm (Band.axial_src_smooth (Strip.frame hm))
  have hr := (R.down.eventually (Strip.valid hm)).and hu.rapid
  refine ⟨hr.mono fun _ hi => hi.1.axial_mult_rapid hi.2,
    (hu.norm.scale hC.le).mono (fun _ => wave_nonneg _) ?_⟩
  filter_upwards [hr,R.down.eventually hb] with i hi he
  apply Carrier.monotone_norm (hi.1.axial_mult_rapid hi.2) hi.2
  intro z x
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,← CubicDecay.axial_value]
  exact mul_le_mul_of_nonneg_right (he _) (norm_nonneg _)

lemma axial_replace_product (hm : ModelSmooth M) (hu : Profile R U) (hp : Profile R P)
    (hq : Profile R Q) (he : Controlled R 9 (fun i => U i - P i))
    (hf : Controlled R 9 (fun i => V i - Q i)) :
    Controlled R 6 (fun i => Carrier.axial_mult M (R.h i) (U i * V i) - Carrier.axial_base M (P i * Q i)) := by
  have ha := axial_mult hm (product_error hu hq he hf)
  have hb := axial_mult_error hm (hq.angular.base.mul hp.angular.base.rapid hp.peak (d := -3))
  refine (ha.add hb).congr (Eventually.of_forall fun i => ?_)
  funext z x
  simp only [Carrier.axial_mult,Pi.add_apply,Pi.sub_apply]
  ring
end Corner.SlowSource

-- Fibre-weighted version of Resonant.SlowSource.Base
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

def axial_rhs (σ : Bool) (M : Cylinder) (h : ℝ) (u : Wave) :=
  if σ then axial_sourceW M h u else axial_sourceK M h u

def axial_coefficient (σ : Bool) (M : Cylinder) (a : ℝ → ℂ) : ℝ → ℂ :=
  (a * (if σ then a else star a)) * Carrier.axial_weight M

def axial_amp (σ : Bool) (S : Scale) (M : Cylinder) (u : Wave) :=
  axial_coefficient σ M (amplitude S u)

lemma axial_circular_amp (σ : Bool) (S : Scale) (hm : ModelSmooth M) (hu : rapidWave u) :
    Circular (axial_amp σ S M u) := by
  have ha := circular S hu
  cases σ
  · exact (ha.mul ha.conj).mul (Carrier.axial_nzero hm)
  · exact (ha.mul ha).mul (Carrier.axial_nzero hm)

lemma axial_rhs_eq (σ : Bool) (M : Cylinder) (h : ℝ) (u : Wave) :
    axial_rhs σ M h u = Carrier.axial_mult M h (u * partner σ u) := by
  cases σ
  · exact axial_sourceK_eq ..
  · exact axial_sourceW_eq ..

lemma axial_main_eq (hg : Ground v S γ) (σ : Bool) (M : Cylinder) (u : Wave) :
    Carrier.axial_base M (bottomWave S u * partner σ (bottomWave S u)) =
      tensor (forcingLine v) (axial_amp σ S M u) := by
  funext z x
  rcases hg.first with hk|hk <;> cases σ <;>
    simp [Carrier.axial_base,bottomWave,pureWave,partner,axial_amp,axial_coefficient,forcingLine,
      tensor,hk,axial,Meridian.angular] <;> ring

theorem axial_replacement (H : Estimates v S M) (hu : Input R v M N U) (σ : Bool) :
    Controlled R 6 (fun i => axial_rhs σ M (R.h i) (U i) -
      tensor (forcingLine v) (axial_amp σ S M (U i))) := by
  obtain ⟨_,hg⟩ := H.ground
  have hp := projected H hu
  have he := SlowProject.error H hu
  simp only [axial_rhs_eq,← axial_main_eq hg]
  exact axial_replace_product H.smooth (profile H hu) hp (partner_profile hp σ) he (partner_error he σ)

lemma axial_sources (H : Estimates v S M) (hu : Input R v M N U) (σ : Bool) :
    Angular R (-3) (fun i => axial_rhs σ M (R.h i) (U i)) := by
  cases σ
  · exact (H.axial_sources hu).1
  · exact (H.axial_sources hu).2
end Corner.SlowSource

-- Fibre-weighted version of Resonant.SlowSource.Tint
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

theorem axial_base_angular (H : Estimates v S M) (hu : Input R v M N U) (σ : Bool) :
    Angular R (-3) (fun i => tensor (forcingLine v) (axial_amp σ S M (U i))) := by
  obtain ⟨_,hg⟩ := H.ground
  have hp := projected H hu
  have he := (partner_profile hp σ).angular.mul hp.angular.base.rapid hp.uniform
  have ht := tint he (Carrier.axial_nzero H.smooth)
  have hb (f : Wave) : Carrier.axial_base M f = f * Meridian.angular (Carrier.axial_weight M) :=
    funext fun z => funext fun x => mul_comm _ _
  simp only [← axial_main_eq hg,hb]
  exact ht
end Corner.SlowSource

-- Fibre-weighted version of Resonant.SlowSource.Radial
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

theorem axial_angular (H : Estimates v S M) (hu : Input R v M N U) (σ : Bool)
    (hf : Radial F₀) :
    Angular R (-3) (fun i => tensor F₀ (axial_amp σ S M (U i))) :=
  shift_line H.cal hf (hu.rapid.mono fun _ hi => axial_circular_amp σ S H.smooth hi)
    (axial_base_angular H hu σ)
end Corner.SlowSource
