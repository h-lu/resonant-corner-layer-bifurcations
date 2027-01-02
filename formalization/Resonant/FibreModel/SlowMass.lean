module
public import Resonant.FibreModel.Slow
public import Resonant.SlowMass.Pair
public import Resonant.SlowMass.Lower
public import Resonant.SlowTrial.Response
public import Resonant.SlowTrial.Limit

@[expose] public noncomputable section
set_option linter.concreteInstances false
variable [warp : Corner.FibreGauge.Warp]

-- Fibre-weighted version of Resonant.SlowMass.Pair
namespace Corner.SlowMass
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

def axial_dual (M : Cylinder) := (Carrier.axial_weight M)⁻¹

lemma axial_weight_ne (hm : ModelSmooth M) (x : ℝ) : Carrier.axial_weight M x ≠ 0 := by
  obtain ⟨_,hd⟩ := (Strip.valid hm).exists
  have hp := div_pos (sq_pos_of_pos (hd.pos x)) (hd.zero_pos x)
  exact Complex.ofReal_ne_zero.mpr (mul_pos (FibreMultiplier.pos _ _ _) hp).ne'

lemma axial_dual_ok (hm : ModelSmooth M) : Circular (axial_dual M) :=
  ⟨(Carrier.axial_nzero hm).smooth.inv (axial_weight_ne hm),(Carrier.axial_nzero hm).per.comp Inv.inv⟩

lemma axial_duality (hm : ModelSmooth M) (a : ℝ → ℂ) :
    Carrier.pair (axial_dual M) (axial_coefficient false M a) = Carrier.pair a a := by
  apply congrArg Carrier.average
  funext x
  have hk : star (Carrier.axial_weight M x) = Carrier.axial_weight M x := Complex.conj_ofReal _
  simp only [axial_dual,Pi.inv_apply,star_inv₀,hk,axial_coefficient,Bool.false_eq_true,
    ↓reduceIte,Pi.mul_apply,Pi.star_apply]
  field_simp [axial_weight_ne hm x]

def axial_density (M : Cylinder) (a : ℝ → ℂ) :=
  avg (fun x => ‖axial_coefficient false M a x‖^2)

lemma axial_shared (σ : Bool) (M : Cylinder) (a : ℝ → ℂ) :
    Carrier.pair (axial_coefficient σ M a) (axial_coefficient σ M a) = (axial_density M a:ℂ) := by
  unfold axial_density
  apply Carrier.self
  intro x
  cases σ <;> simp [axial_coefficient]

lemma axial_density_eq (S : Scale) (hm : ModelSmooth M) (ha : Circular a₀) :
    axial_density M a₀ = waveNorm (pureWave S (axial_coefficient false M a₀)) ^ 2 := by
  apply Complex.ofReal_injective
  rw [← axial_shared false,Complex.ofReal_pow]
  exact mass_eq S ((ha.mul ha.conj).mul (Carrier.axial_nzero hm))
end Corner.SlowMass

-- Fibre-weighted version of Resonant.SlowMass.Lower
namespace Corner.SlowMass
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

def axial_floorValue (S : Scale) (M : Cylinder) :=
  (1/4 / (1 + waveNorm (pureWave S (axial_dual M))))^2

lemma axial_floor_pos (S : Scale) (M : Cylinder) : 0 < axial_floorValue S M := by
  have hp := wave_nonneg (pureWave S (axial_dual M))
  unfold axial_floorValue
  positivity

lemma axial_lower (hm : ModelSmooth M) (ha : Circular a₀) (hh : 1/4 ≤ waveNorm (pureWave S a₀)^2) :
    axial_floorValue S M ≤ axial_density M a₀ := by
  have hc : Circular (axial_coefficient false M a₀) := (ha.mul ha.conj).mul (Carrier.axial_nzero hm)
  have he := norm_bound (GroundSlice.rapid S (axial_dual_ok hm)) (GroundSlice.rapid S hc)
  rw [pure_pair,axial_duality hm,mass_eq S ha,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (wave_nonneg _)] at he
  have hp := wave_nonneg (pureWave S (axial_dual M))
  have hq := wave_nonneg (pureWave S (axial_coefficient false M a₀))
  rw [axial_density_eq S hm ha,axial_floorValue]
  apply pow_le_pow_left₀ (by positivity)
  rw [div_le_iff₀' (by positivity),add_mul,one_mul]
  exact (hh.trans he).trans (le_add_of_nonneg_left hq)

theorem axial_positive (H : Estimates v S M) (hu : Input R v M N U)
    (hn : ∀ᶠ i in R.l, 2*(bracket (U i) (U i)).re = 1) :
    ∀ᶠ i in R.l, axial_floorValue S M ≤ axial_density M (amplitude S (U i)) := by
  obtain ⟨_,hg⟩ := H.ground
  have he := (SlowProject.error H hu).norm.tends
  filter_upwards [hu.rapid,hn,he.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/2))]
    with i hi hj hk
  have hh := mass_split hg hi M
  rw [normalized hi hj] at hh
  apply axial_lower H.smooth (circular S hi)
  change waveNorm (restWave S (U i)) ≤ _ at hk
  change 1/4 ≤ waveNorm (bottomWave S (U i))^2
  linarith only [hh,pow_le_pow_left₀ (wave_nonneg _) hk 2]
end Corner.SlowMass

-- Fibre-weighted version of Resonant.SlowTrial.Response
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

def axial_model (σ : Bool) (S : Scale) (M : Cylinder) (F : Line) (u : Wave) :=
  tensor F (axial_amp σ S M u)

lemma axial_model_pair (hr : Response v (shift σ) p₀ F₀) (S : Scale) (M : Cylinder) (u : Wave) :
    bracket (axial_model σ S M (forcingLine v) u) (axial_model σ S M F₀ u) =
      ((p₀ * SlowMass.axial_density M (amplitude S u):ℝ):ℂ) := by
  rw [axial_model,axial_model,Carrier.separated,← hr.value,axial_amp,SlowMass.axial_shared,Complex.ofReal_mul]

lemma axial_model_size (H : Estimates v S M) (hu : Input R v M N U)
    (hr : Response v (shift σ) p₀ F₀) :
    SlowSup.Bound R (-3) (fun i => size S M (R.h i) (axial_model σ S M F₀ (U i))) := by
  obtain ⟨_,hg⟩ := H.ground
  have ht := SlowSource.axial_angular H hu σ hr.radial
  refine strong_size hg.potential ht.base (output_cost σ v M (axial_base_angular H hu σ).base ht) ?_
  exact hu.rapid.mono fun _ hi => strong hr (axial_circular_amp σ S H.smooth hi) M _
end Corner.SlowTrial

-- Fibre-weighted version of Resonant.SlowTrial.Limit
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

theorem axial_accuracy (H : Estimates v S M) (hu : Input R v M N U)
    (hc : ∀ᶠ i in R.l, |SlowSpan.center v (R.h i) (N i)| ≤ R.h i / 2)
    (hr : Response v (shift σ) p₀ F₀)
    (hw : Controlled R (-3) W)
    (hi : ∀ᶠ i in R.l, CInverse v M (R.h i) (degree σ (N i))
      (axial_rhs σ M (R.h i) (U i)) (W i))
    (hb : ∀ᶠ i in R.l, bracket (axial_rhs σ M (R.h i) (U i)) (W i) = (B₀ i:ℂ)) :
    SlowSup.Bound R 2 (fun i =>
      |B₀ i - p₀ * SlowMass.axial_density M (amplitude S (U i))|) := by
  have ht := SlowSource.axial_angular H hu σ hr.radial
  have he := compare_cost H hc hw (SlowSource.axial_sources H hu σ).base (axial_base_angular H hu σ).base ht
    (axial_replacement H hu σ) (axial_model_size H hu hr)
    (hu.rapid.mono fun i hh => strong hr (axial_circular_amp σ S H.smooth hh) M _) hi hb
  refine he.congr (Eventually.of_forall fun i => ?_)
  change _ = ‖(B₀ i:ℂ) - bracket (axial_model σ S M (forcingLine v) (U i))
    (axial_model σ S M F₀ (U i))‖
  rw [axial_model_pair hr,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]

theorem axial_limit (H : Estimates v S M) (hu : Input R v M N U)
    (hc : ∀ᶠ i in R.l, |SlowSpan.center v (R.h i) (N i)| ≤ R.h i / 2)
    (hp : ResolventMoment v (shift σ) p₀) (hw : Controlled R (-3) W)
    (hi : ∀ᶠ i in R.l, CInverse v M (R.h i) (degree σ (N i))
      (axial_rhs σ M (R.h i) (U i)) (W i))
    (hb : ∀ᶠ i in R.l, bracket (axial_rhs σ M (R.h i) (U i)) (W i) = (B₀ i:ℂ)) :
    Tendsto (fun i => |B₀ i - p₀ * SlowMass.axial_density M (amplitude S (U i))|) R.l (𝓝 0) := by
  obtain ⟨_,hr⟩ := Carrier.response H.cal
    (show 0 ≤ shift σ by cases σ <;> norm_num [shift])
    (show shift σ ≠ 1 by cases σ <;> norm_num [shift]) hp
  exact (axial_accuracy H hu hc hr hw hi hb).tends
end Corner.SlowTrial
