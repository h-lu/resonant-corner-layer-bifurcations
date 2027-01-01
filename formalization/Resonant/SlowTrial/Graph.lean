module
public import Resonant.SlowMass.Lower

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
open SlowMass (density)
open Carrier (Response)
variable {m₀ : ι → ℕ} {p₀ : ℝ} {B₀ : ι → ℝ}

lemma decomposition (hv : Calibrated v) (hd : Strip.Valid M h) (hs : S.L.potential = v.lower)
    (hw : rapidWave w) (hu : rapidWave u) (m : ℕ) :
    cylinderForm v M h m w u = FlatForm.core S M h hw hu + ((h*m)^2:ℝ) * bracket w u +
      SlowEnergy.change S M h 0 w u := by
  have he := mul_left_cancel₀ period_ne
    ((SlowSpan.shifted hd hs hw hu m).trans (SlowSpan.form_eq hd hs hw hu).symm)
  rw [SlowEnergy.split hv hs hd hw hu,SlowEnergy.free_eq hv hs hw hu,
    SlowSpan.center,Complex.ofReal_sub] at he
  linear_combination he

lemma size_core (S : Scale) (M : Cylinder) (h : ℝ) (hu : rapidWave u) :
    size S M h u^2 = (FlatForm.core S M h hu hu).re + S.d * waveNorm u^2 := by
  apply mul_left_cancel₀ Meridian.positive.ne'
  rw [SlowEnergy.size_sq _ _ _ hu,mul_div_cancel₀ _ Meridian.positive.ne',mul_add,
    ← Complex.re_ofReal_mul,FlatForm.core,mul_div_cancel₀ _ period_ne,
    Rungs.weight,Rayleigh.mass,J_lift,(read (Meridian.mem hu)).norm_sq,mul_left_comm period]
  rfl

lemma size_bound (hu : rapidWave u) (hf : rapidWave f)
    (he : (FlatForm.core S M h hu hu).re ≤ (bracket u f).re + (1/2)*size S M h u^2) :
    size S M h u ≤ Real.sqrt (2 * (waveNorm u * waveNorm f +
      |S.d| * (waveNorm u * waveNorm u))) := by
  have ht := (Complex.re_le_norm _).trans (norm_bound hu hf)
  have hk := mul_le_mul_of_nonneg_right (le_abs_self S.d) (sq_nonneg (waveNorm u))
  have hz : size S M h u ^ 2 ≤ 2 * (waveNorm u * waveNorm f +
      |S.d| * (waveNorm u * waveNorm u)) := by
    linarith only [ht,hk,he,size_core S M h hu]
  exact (Real.le_sqrt (size_nn ..) ((sq_nonneg _).trans hz)).mpr hz

lemma graph_bound (S : Scale) (M : Cylinder) (hu : Controlled R d U) (hf : Controlled R d V)
    (he : ∀ᶠ i in R.l, size S M (R.h i) (U i) ≤ Real.sqrt
      (2 * (waveNorm (U i) * waveNorm (V i) +
        |S.d| * (waveNorm (U i) * waveNorm (U i))))) :
    SlowSup.Bound R d (fun i => size S M (R.h i) (U i)) :=
  (((hu.norm.mul hf.norm).add ((hu.norm.mul hu.norm).scale (abs_nonneg S.d))).scale
    (by norm_num : (0:ℝ) ≤ 2)).sqrt.mono (fun _ => size_nn ..) he

lemma strong_size (hs : S.L.potential = v.lower) (hu : Controlled R d U)
    (hf : Controlled R d V) (he : ∀ᶠ i in R.l, Carrier.Strong v M (R.h i) (V i) (U i)) :
    SlowSup.Bound R d (fun i => size S M (R.h i) (U i)) := by
  apply graph_bound S M hu hf
  filter_upwards [hu.rapid,hf.rapid,he] with i hi hj hk
  apply size_bound hi hj
  rw [Carrier.Strong.apply hs hj hi hk hi]
  exact le_add_of_nonneg_right (by positivity)

end Corner.SlowTrial
