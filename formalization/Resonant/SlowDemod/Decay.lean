module
public import Resonant.SlowParseval.Estimate
public import Resonant.CubicDecay.Decay

@[expose] public noncomputable section
namespace Corner.SlowDemod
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
open CubicDecay (Bounded Slow tone osc)
variable {P₀ : PhaseFamily} {A₀ : ι → ℂ}

def UniformDecay (R : Regime ι) (U : ι → Wave) :=
  (∀ᶠ i in R.l, rapidWave (U i)) ∧ ∀ k : ℕ, ∃ C > 0, ∀ᶠ i in R.l, WaveError (U i) k 2 C

lemma UniformDecay.step (hu : UniformDecay R U) : UniformDecay R (fun i => dx (U i)) := by
  refine ⟨hu.1.mono fun _ hi => dx_rapid hi,fun k => ?_⟩
  obtain ⟨C,hC,hb⟩ := hu.2 (k+1)
  let T : ((ℝ × ℝ) →L[ℝ] ℂ) →L[ℝ] ℂ := ContinuousLinearMap.apply ℝ ℂ (0,1)
  refine ⟨(‖T‖+1)*C,by positivity,?_⟩
  filter_upwards [hu.1,hb] with i hi hj z x
  have ht := hi.1.fderiv_right (m := ∞) (by simp)
  rw [dx_eq hi]
  change (1+|z|)^2 * ‖iteratedFDeriv ℝ k (T ∘ fderiv ℝ (Function.uncurry (U i))) (z,x)‖ ≤ _
  rw [T.iteratedFDeriv_comp_left ht.contDiffAt (by simp)]
  refine (mul_le_mul_of_nonneg_left (T.norm_compContinuousMultilinearMap_le _) (by positivity)).trans ?_
  rw [norm_iteratedFDeriv_fderiv,mul_left_comm]
  exact mul_le_mul (by linarith) (hj z x) (by positivity) (by positivity)

def major (p : ℝ × ℝ) := (1+p.1^2)⁻¹
def coefficient := ∫ p, major p ∂meridianMeasure

lemma major_integrable : Integrable major meridianMeasure := by
  unfold major
  simpa [meridianMeasure,circleMeasure] using
    integrable_inv_one_add_sq.mul_prod (integrable_const (μ := circleMeasure) (1:ℝ))

lemma basic (hb : WaveError u 0 2 C) (z x : ℝ) :
    ‖u z x‖ ≤ C * major (z,x) := by
  have he := hb z x
  rw [norm_iteratedFDeriv_zero,Function.uncurry_apply_pair] at he
  rw [major,← div_eq_mul_inv,le_div_iff₀ (by positivity),mul_comm]
  exact (mul_le_mul_of_nonneg_right (by nlinarith [sq_abs z,abs_nonneg z] :
    1+z^2 ≤ (1+|z|)^2) (norm_nonneg _)).trans he

lemma mass_estimate (hu : rapidWave u) (hb : WaveError u 0 2 C) :
    waveNorm u ≤ Real.sqrt (C^2*coefficient/period) := by
  have hh : waveNorm u ^ 2 ≤ C^2*coefficient/period := by
    rw [le_div_iff₀' Meridian.positive,← Meridian.mass_eq (Meridian.mem hu),coefficient,
      ← integral_const_mul]
    apply integral_mono (sq_int (Meridian.mem hu)) (major_integrable.const_mul _)
    intro p
    refine (pow_le_pow_left₀ (norm_nonneg _) (basic hb p.1 p.2) 2).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_of_le_one (by unfold major; positivity)
      (inv_le_one_of_one_le₀ (by nlinarith)) (by decide)) (sq_nonneg _)
  exact (Real.le_sqrt (wave_nonneg _) ((sq_nonneg _).trans hh)).mpr hh

lemma UniformDecay.base (hu : UniformDecay R U) : Bounded R U := by
  obtain ⟨C,hC,hb⟩ := hu.2 0
  refine ⟨C+Real.sqrt (C^2*coefficient/period),by positivity,?_⟩
  filter_upwards [hu.1,hb] with i hi hj
  refine ⟨hi,(mass_estimate hi hj).trans (le_add_of_nonneg_left hC.le),fun z x =>
    (basic hj z x).trans ((mul_le_of_le_one_right hC.le ?_).trans
      (le_add_of_nonneg_right (Real.sqrt_nonneg _)))⟩
  exact inv_le_one_of_one_le₀ (by nlinarith)

theorem UniformDecay.slow (hu : UniformDecay R U) : Slow R U := by
  intro n
  induction n generalizing U with
  | zero => exact hu.base
  | succ n ih =>
    simpa only [Function.iterate_succ_apply] using ih hu.step

end Corner.SlowDemod
