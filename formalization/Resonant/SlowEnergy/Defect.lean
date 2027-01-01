module
public import Resonant.SlowEnergy.Error

@[expose] public noncomputable section
namespace Corner.SlowEnergy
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

lemma terms_bound (H : Thin S M h l) (hm : ModelSmooth M)
    (hd : Strip.Valid M h) (hw : rapidWave w) (hu : rapidWave u)
    (hn : k+n ≤ l) (hb : ∀ i ≤ n, size S M h (angle i u) ≤ B) :
    ‖terms S M h n k w u‖ ≤ 2^n * price M * root h^9 * B * size S M h w := by
  induction n generalizing k u with
  | zero =>
    rw [terms,pow_zero,one_mul]
    refine (H.change_bound hn hm hd hw hu).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hb 0 le_rfl)
      (mul_nonneg (price_nn M) (pow_nonneg (root_pos hd.hp).le _))) (size_nn ..)
  | succ n ih =>
    have h₁ := ih (dx_rapid hu) (k := k) (by omega) (fun i hi => hb (i+1) (by omega))
    have h₂ := ih hu (k := k+1) (by omega) (fun i hi => hb i (by omega))
    rw [terms]
    exact ((norm_add_le ..).trans (add_le_add h₁ h₂)).trans_eq (by ring)

lemma controlled (M : Cylinder) (n : ℕ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), 2^n * price M * root h ^ 9 ≤ root h^8 := by
  have ht : Tendsto (fun h => 2^n * price M * root h) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using root_zero.const_mul (2^n*price M)
  filter_upwards [ht.eventually (ge_mem_nhds one_pos)] with h hh
  rw [show 9 = 8+1 by rfl,pow_succ',← mul_assoc]
  exact (mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ root h^8)).trans_eq (one_mul _)

lemma diagonal (hv : Calibrated v) (hs : S.L.potential = v.lower)
    (hm : ModelSmooth M) (hd : Strip.Valid M h)
    (H : Thin S M h n) (hc : 2^n * price M * root h ^ 9 ≤ root h^8)
    (hu : rapidWave u) (hf : rapidWave f)
    (he : ∀ w, rapidWave w → SlowSpan.form v M h w u = bracket w f)
    (hb : ∀ i ≤ n, size S M h (angle i u) ≤ B)
    (hh : waveNorm (angle n f) ≤ root h^8 * D) :
    (free v S M h (angle n u) (angle n u)).re ≤
      root h^8 * (D+B) * size S M h (angle n u) := by
  have h₀ := rapid hu n
  have hs₀ := size_nn S M h (angle n u)
  apply (Complex.re_le_norm _).trans
  rw [equation hv hs hd hu hf he n h₀]
  apply (norm_sub_le ..).trans
  rw [mul_add,add_mul]
  refine add_le_add ((norm_bound h₀ (rapid hf n)).trans ?_)
    ((terms_bound H hm hd h₀ hu (k := 0) (by simp) hb).trans ?_)
  · rw [mul_comm (waveNorm _)]
    exact mul_le_mul hh (wave_le S M h h₀) (wave_nonneg _) ((wave_nonneg _).trans hh)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hc (hs₀.trans (hb n le_rfl))) hs₀

end Corner.SlowEnergy
