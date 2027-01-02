module
public import Resonant.SlowMass.Pair

@[expose] public noncomputable section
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

def floorValue (S : Scale) (M : Cylinder) :=
  (1/4 / (1 + waveNorm (pureWave S (dual M))))^2

lemma floor_pos (S : Scale) (M : Cylinder) : 0 < floorValue S M := by
  have hp := wave_nonneg (pureWave S (dual M))
  unfold floorValue
  positivity

lemma lower (hm : ModelSmooth M) (ha : Circular a₀) (hh : 1/4 ≤ waveNorm (pureWave S a₀)^2) :
    floorValue S M ≤ density M a₀ := by
  have hc : Circular (coefficient false M a₀) := (ha.mul ha.conj).mul (Carrier.nzero hm)
  have he := norm_bound (GroundSlice.rapid S (dual_ok hm)) (GroundSlice.rapid S hc)
  rw [pure_pair,duality hm,mass_eq S ha,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (wave_nonneg _)] at he
  have hp := wave_nonneg (pureWave S (dual M))
  have hq := wave_nonneg (pureWave S (coefficient false M a₀))
  rw [density_eq S hm ha,floorValue]
  apply pow_le_pow_left₀ (by positivity)
  rw [div_le_iff₀' (by positivity),add_mul,one_mul]
  exact (hh.trans he).trans (le_add_of_nonneg_left hq)

lemma normalized (hu : rapidWave u) (he : 2 * (bracket u u).re = 1) :
    waveNorm u ^ 2 = 1/2 := by
  rw [self hu,← Complex.ofReal_pow,Complex.ofReal_re] at he
  linarith only [he]

lemma input (hs : ∀ᶠ i in R.l, U i ∈ SlowSpan.sector v M (R.h i) (N i))
    (hn : ∀ᶠ i in R.l, 2*(bracket (U i) (U i)).re = 1) :
    Input R v M N U := by
  refine ⟨hs,(SlowSup.Bound.const R zero_le_one).mono (fun _ => wave_nonneg _) ?_⟩
  filter_upwards [hs,hn] with i hi hj
  nlinarith only [normalized (SlowSpan.rapid hi) hj]

theorem positive (H : Estimates v S M) (hu : Input R v M N U)
    (hn : ∀ᶠ i in R.l, 2*(bracket (U i) (U i)).re = 1) :
    ∀ᶠ i in R.l, floorValue S M ≤ density M (amplitude S (U i)) := by
  obtain ⟨_,hg⟩ := H.ground
  have he := (SlowProject.error H hu).norm.tends
  filter_upwards [hu.rapid,hn,he.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/2))]
    with i hi hj hk
  have hh := mass_split hg hi M
  rw [normalized hi hj] at hh
  apply lower H.smooth (circular S hi)
  change waveNorm (restWave S (U i)) ≤ _ at hk
  change 1/4 ≤ waveNorm (bottomWave S (U i))^2
  linarith only [hh,pow_le_pow_left₀ (wave_nonneg _) hk 2]

end Corner.SlowMass
