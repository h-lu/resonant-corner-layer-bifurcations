module
public import Resonant.SlowSup.Mean

@[expose] public noncomputable section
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

lemma pair_le (hφ : UnitMask φ) (hf : rapidWave f) (hg : rapidWave g)
    (ha : waveNorm f ≤ A) (hb : waveNorm g ≤ B) (p : Orbit.Plane) :
    ‖mean φ (rep (f*g)) p.1 p.2‖ ≤ period*A*B :=
  (paired hφ hf hg p).trans (mul_le_mul (mul_le_mul_of_nonneg_left ha Meridian.positive.le)
    hb (Real.sqrt_nonneg _) (mul_nonneg Meridian.positive.le ((show 0 ≤ waveNorm f from
      Real.sqrt_nonneg _).trans ha)))

lemma dz_mul (hf : rapidWave f) (hg : rapidWave g) :
    dz (f*g) = dz f * g + f * dz g := by
  funext z x
  exact ((has_dz hf z x).mul (has_dz hg z x)).deriv

lemma product_derivative (hφ : UnitMask φ) (hf : rapidWave f) (hg : rapidWave g)
    (hf₁ : waveNorm f ≤ A) (hg₁ : waveNorm g ≤ A)
    (hf₂ : waveNorm (dx f) ≤ B) (hg₂ : waveNorm (dx g) ≤ B) (p : Orbit.Plane) :
    ‖mean φ (rep (dx (f*g))) p.1 p.2‖ ≤ period*B*A + period*A*B := by
  rw [CubicDecay.dx_mul hf hg,mean_add (mul_rapid (dx_rapid hf) hg) (mul_rapid hf (dx_rapid hg))]
  exact (norm_add_le ..).trans (add_le_add (pair_le hφ (dx_rapid hf) hg hf₂ hg₁ p)
    (pair_le hφ hf (dx_rapid hg) hf₁ hg₂ p))

lemma square (hf : rapidWave f) (hf₁ : waveNorm f ≤ A) (hf₂ : waveNorm (dz f) ≤ A)
    (hg₁ : waveNorm (dx f) ≤ B) (hg₂ : waveNorm (dz (dx f)) ≤ B) (p : Orbit.Plane) :
    ‖f p.1 p.2‖ ^ 2 ≤ 3 * period*A*A + 6 * period*A*B := by
  have hz := dz_rapid hf
  rw [Words.mixed hf] at hg₂
  have he := SupWave.point_value (mul_rapid hf hf) p
  rw [dz_mul hf hf,mean_add (mul_rapid hz hf) (mul_rapid hf hz),
    Ripple.add_x (mul_rapid hz hf) (mul_rapid hf hz),
    mean_add (dx_rapid (mul_rapid hz hf)) (dx_rapid (mul_rapid hf hz))] at he
  rw [sq,← norm_mul,← show _ = f p.1 p.2 * f p.1 p.2 from he]
  have hp := pair_le unit_one hf hf hf₁ hf₁ p
  have hx := product_derivative unit_x hf hf hf₁ hf₁ hg₁ hg₁ p
  have hd := pair_le unit_z hz hf hf₂ hf₁ p
  have hw := pair_le unit_z hf hz hf₁ hf₂ p
  have hk := product_derivative unit_both hz hf hf₂ hf₁ hg₂ hg₁ p
  have ht := product_derivative unit_both hf hz hf₁ hf₂ hg₁ hg₂ p
  refine (norm_add_le ..).trans ((add_le_add ((norm_add_le ..).trans (add_le_add hp hx))
    ((norm_add_le ..).trans (add_le_add ((norm_add_le ..).trans (add_le_add hd hw))
      ((norm_add_le ..).trans (add_le_add hk ht))))).trans_eq ?_)
  ring

theorem point (hf : rapidWave f) (h₁ : size S M h f ≤ A) (h₂ : size S M h (dx f) ≤ B)
    (z x : ℝ) : ‖f z x‖^2 ≤ 3 * period*A*A + 6 * period*A*B :=
  square hf ((wave_le _ _ _ hf).trans h₁) ((vertical _ _ _ hf).trans h₁)
    ((wave_le _ _ _ (dx_rapid hf)).trans h₂) ((vertical _ _ _ (dx_rapid hf)).trans h₂) (z,x)

end Corner.SlowSup
