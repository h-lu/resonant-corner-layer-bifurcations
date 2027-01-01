module
public import Resonant.FibreModel.SlowMass
public import Resonant.SlowSign.Data
public import Resonant.SlowSign.Positive

@[expose] public noncomputable section
set_option linter.concreteInstances false
variable [warp : Corner.FibreGauge.Warp]

-- Fibre-weighted version of Resonant.SlowSign.Data
namespace Corner.SlowSign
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
open SlowTrial (degree offset)
open Centers (drift drift_pos energy_eq)

structure AxialSample (v : Normal) (M : Cylinder) where
  h : ℝ
  m : ℕ
  u : Wave
  allowed : Allowed v M h m
  center : |SlowSpan.center v h m| ≤ h/2
  sector : u ∈ SlowSpan.sector v M h m
  mass : 2*(bracket u u).re = 1
  w : Bool → Wave
  b : Bool → ℝ
  inverse : ∀ σ, CInverse v M h (degree σ m) (axial_rhs σ M h u) (w σ)
  pair : ∀ σ, bracket (axial_rhs σ M h u) (w σ) = (b σ:ℂ)

def axial_regime (v : Normal) (M : Cylinder) : Regime (AxialSample v M) :=
  ⟨comap AxialSample.h (𝓝[>] 0),AxialSample.h,tendsto_comap⟩

lemma axial_center : ∀ᶠ i in (axial_regime v M).l, |SlowSpan.center v i.h i.m| ≤ i.h/2 :=
  Eventually.of_forall AxialSample.center

lemma axial_mass : ∀ᶠ i in (axial_regime v M).l, 2*(bracket i.u i.u).re = 1 :=
  Eventually.of_forall AxialSample.mass

lemma axial_input : Input (axial_regime v M) v M AxialSample.m AxialSample.u :=
  SlowMass.input (Eventually.of_forall AxialSample.sector) axial_mass

lemma axial_inverse (H : Estimates v S M) (ht : M.toroidal = true) (hw : Waves v M L ψ)
    (hz : ZeroBound v M) (σ : Bool) :
    Controlled (axial_regime v M) (-3) (fun i => i.w σ) := by
  cases σ
  · exact hz (SlowSource.axial_sources H axial_input false) (Eventually.of_forall fun i => i.allowed.zero)
      (Eventually.of_forall fun i => i.inverse false)
  exact twice H.cal H.smooth ht hw axial_center (SlowSource.axial_sources H axial_input true).base
    (Eventually.of_forall fun i => i.inverse true)

lemma axial_asymptotic (H : Estimates v S M) (ht : M.toroidal = true) (hw : Waves v M L ψ)
    (hz : ZeroBound v M) (hp : ResolventMoment v (SlowTrial.shift σ) p₀) :
    Tendsto (fun i : AxialSample v M => |i.b σ - p₀ * SlowMass.axial_density M (amplitude S i.u)|)
      (axial_regime v M).l (𝓝 0) :=
  SlowTrial.axial_limit H axial_input axial_center hp (axial_inverse H ht hw hz σ)
    (Eventually.of_forall fun i => i.inverse σ) (Eventually.of_forall fun i => i.pair σ)
end Corner.SlowSign

-- Fibre-weighted version of Resonant.SlowSign.Positive
namespace Corner.SlowSign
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
open SlowTrial (degree offset)
open Centers (drift drift_pos energy_eq)

lemma axial_moments (hv : Calibrated v) (hm : ModelSmooth M) :
    ∃ p q, ResolventMoment v 0 p ∧ ResolventMoment v 4 q ∧ 0 < -(4*p+2*q) := by
  obtain ⟨_,⟨p,q,hp,hq,rfl,hk⟩,_⟩ := axial_bstar hv hm
  rw [neg_mul,← mul_neg] at hk
  exact ⟨p,q,hp,hq,pos_of_mul_pos_right hk (axial_average_positive hm).le⟩

lemma axial_sample_positive (H : Estimates v S M) (ht : M.toroidal = true) (hw : Waves v M L ψ)
    (hz : ZeroBound v M) :
    ∃ c > 0, ∀ᶠ i in (axial_regime v M).l, c ≤ -4*i.b false-2*i.b true := by
  obtain ⟨p,q,hp,hq,hk⟩ := axial_moments H.cal H.smooth
  let c := -(4*p+2*q) * SlowMass.axial_floorValue S M / 2
  have hc : 0 < c := half_pos (mul_pos hk (SlowMass.axial_floor_pos S M))
  have hf := axial_asymptotic H ht hw hz (σ := false) hp
  have hg := axial_asymptotic H ht hw hz (σ := true) hq
  refine ⟨c,hc,?_⟩
  have he : 0 < c/6 := by positivity
  filter_upwards [hf.eventually (ge_mem_nhds he),hg.eventually (ge_mem_nhds he),
    SlowMass.axial_positive H axial_input axial_mass] with i hi hj hs
  have hh := mul_le_mul_of_nonneg_left hs hk.le
  have h₀ : -(4*p+2*q) * SlowMass.axial_floorValue S M = 2*c := by unfold c; ring
  linarith only [h₀,hh,(abs_le.mp hi).2,(abs_le.mp hj).2]

theorem axial_positive (H : Estimates v S M) (ht : M.toroidal = true) (hw : Waves v M L ψ)
    (hz : ZeroBound v M) : SlowSpan.AxialPositive v M := by
  obtain ⟨c,hc,he⟩ := axial_sample_positive H ht hw hz
  refine ⟨c,hc,?_⟩
  filter_upwards [eventually_comap.mp he] with h hh m ha hm u hu hn Q hQ
  obtain ⟨p,q,⟨w,hi,hp⟩,⟨y,hj,hq⟩,rfl⟩ := hQ
  let i : AxialSample v M := ⟨h,m,u,ha,hm,hu,hn,(fun σ => if σ then y else w),
    (fun σ => if σ then q else p),by rintro (_|_) <;> assumption,by rintro (_|_) <;> assumption⟩
  exact hh i rfl
end Corner.SlowSign
