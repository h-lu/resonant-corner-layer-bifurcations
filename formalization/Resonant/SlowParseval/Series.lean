module
public import Resonant.SlowSign.Positive

@[expose] public noncomputable section
namespace Corner.SlowParseval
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
variable {e₀ : ℕ → Wave} {B₁ : HilbertBasis ℕ ℂ Meridian.H} {D₀' : Realization v M h m}

lemma scalar_norm (hu : rapidWave u) {y : Meridian.H} (he : Rep (Meridian.unit • y) e) :
    ‖bracket e u‖^2 = period⁻¹ * ‖⟪y,rep u⟫_ℂ‖^2 := by
  have hp := Meridian.positive
  rw [he.bracket_eq (read (Meridian.mem hu)),inner_smul_left,norm_div,norm_mul,
    RCLike.norm_conj,Meridian.unit,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_eq_abs,abs_of_pos hp,abs_of_nonneg (Real.sqrt_nonneg _),div_pow,mul_pow,
    Real.sq_sqrt hp.le]
  field_simp

lemma series (hu : rapidWave u) (he : ∀ i, Rep (Meridian.unit • B₁ i) (e₀ i)) :
    HasSum (fun i => ‖bracket (e₀ i) u‖^2) (waveNorm u^2) := by
  have hs := (sq_sum B₁ (rep u)).mul_left period⁻¹
  rw [(read (Meridian.mem hu)).norm_sq,inv_mul_cancel_left₀ Meridian.positive.ne'] at hs
  simpa only [scalar_norm hu (he _)] using hs

def decay (i : ℕ) : ℝ := 1 / ((i:ℝ)+1)^2

lemma summable : Summable decay := by
  have ht := (summable_nat_add_iff 1).mpr
    (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))
  unfold decay
  simpa using ht

def total := ∑' i, decay i
lemma total_nn : 0 ≤ total := tsum_nonneg fun i => by unfold decay; positivity

lemma sum_bound (hu : rapidWave u) (hf : rapidWave f)
    (he : ∀ i, Rep (Meridian.unit • B₁ i) (e₀ i))
    (hh : ∀ i : ℕ, ((i:ℝ)+1)*‖bracket (e₀ i) u‖ ≤ A ∨
      ‖bracket (e₀ i) u‖ ≤ B*‖bracket (e₀ i) f‖) :
    waveNorm u ^ 2 ≤ A^2 * total + B^2 * waveNorm f ^ 2 := by
  apply hasSum_le _ (series hu he)
    ((summable.hasSum.mul_left (A^2)).add ((series hf he).mul_left (B^2)))
  intro i
  rcases hh i with hi|hi
  · apply le_add_of_le_of_nonneg _ (by positivity)
    rw [decay,← mul_div_assoc,mul_one,le_div_iff₀ (by positivity),mul_comm,← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hi _
  apply le_add_of_nonneg_of_le (by unfold decay; positivity)
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) hi _

end Corner.SlowParseval
