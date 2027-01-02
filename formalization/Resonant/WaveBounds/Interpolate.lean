module
public import Resonant.WaveBounds.Orders

@[expose] public noncomputable section
namespace Corner.WaveBounds
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Words
open Away GraphBounds
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {S : Scale} {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {c C h t k a b z x : ℝ} {i j n m l : ℕ} {σ : Bool} {α β : ℂ}
  {f g u w e d : Wave} {s r : List Letter} {D : Letter}
  {A : RaySeries.Terms} {d₁ : Data 2} {D₁ : Set (Corner.E 2)}
  {ι : Type} {R : Regime ι} {F G : ι → Wave} {X : ι → ℂ} {N : ι → ℕ}
variable {q : Point v M S L ψ c C}
open Ripple Harmonics
variable {Z Y : Window v M → Wave} {B : ℝ → Wave} {p : Window v M}
variable {Y₀ : ℕ → ι → Wave}


lemma Tame.cost (hf : Tame R F) (s : List Letter) :
    Cost R false (fun i => waveNorm (run s (F i))) := by
  have ht : Rate R false (fun i => waveNorm (run s (F i))) := hf.growth s
  exact Cost.of_le ht (Eventually.of_forall fun i =>
    (Real.norm_of_nonneg (Quartic.wave_nonneg _)).le)

lemma gain (hf : Tame R F) (he : Cost R true (fun i => waveNorm (F i))) (D : Letter) :
    Cost R true (fun i => waveNorm (gen D (F i))) := by
  have hh := JetPull.sqrt_flat (he.mul (hf.cost [D,D]))
  apply Cost.of_le hh
  filter_upwards with i
  rw [Real.norm_of_nonneg (Quartic.wave_nonneg _),Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.le_sqrt (Quartic.wave_nonneg _) (mul_nonneg (Quartic.wave_nonneg _)
    (Quartic.wave_nonneg _)) |>.mpr (energy_step (hf.rapid i) D)

lemma interpolation (hf : Tame R F) (he : Cost R true (fun i => waveNorm (F i)))
    (s : List Letter) : Cost R true (fun i => waveNorm (run s (F i))) := by
  induction s generalizing F with
  | nil => exact he
  | cons d s ih =>
    have hh : Tame R (fun i => run s (F i)) := by
      refine ⟨fun i => Words.rapid s (hf.rapid i),fun r => ?_⟩
      simpa only [Words.append] using hf.growth (r++s)
    exact gain hh (ih hf he) d

lemma demod_sub (n : ℕ) (f g : Wave) :
    demodulate n (f-g) = demodulate n f - demodulate n g :=
  funext fun _ => funext fun _ => mul_sub ..

lemma residual_norm (H : WaveGram.Approximation v M S L ψ c C A)
    (j : ℕ) (q : Point v M S L ψ c C) :
    waveNorm (residual A (j,q)) =
    waveNorm (WaveGram.polynomial v M A j q.h q.n - ψ q.h q.n 0) := by
  change waveNorm (actual q - trunc A (j+2) q) = _
  rw [actual,Point.wave,WaveGram.symm (demod_rapid q.frame.1 _) (trunc_rapid H (j+2) q)]
  rw [← demod_poly A j q,← demod_sub,same_norm]

lemma powers (R : Regime ι) :
    Cost (orders R) true (fun p => R.h p.2 ^ p.1) := by
  intro K
  obtain ⟨n,hn⟩ := exists_nat_gt K
  apply eventually_orders.mpr
  filter_upwards [eventually_ge_atTop n] with j hj
  filter_upwards [R.scale] with i hi
  change ‖R.h i ^ j‖ ≤ R.h i ^ K
  rw [Real.norm_of_nonneg (pow_nonneg hi.1.le _),← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_ge hi.1 hi.2
    (hn.le.trans (Nat.cast_le.mpr hj))

theorem residual_small (H : WaveGram.Approximation v M S L ψ c C A) :
    Cost (orders (regime v M S L ψ c C)) true (fun p => waveNorm (residual A p)) := by
  let R := regime v M S L ψ c C
  apply Cost.of_le ((powers R).mul_left (Cost.const _ (127:ℝ)))
  apply eventually_orders.mpr
  filter_upwards [eventually_gt_atTop 0] with j hj
  filter_upwards [R.down.eventually (H.estimate j hj)] with q hq
  rw [Real.norm_of_nonneg (Quartic.wave_nonneg _),residual_norm H]
  exact (hq q.n q.near).trans (Real.le_norm_self _)


theorem weighted_L2 (hv : Calibrated v) (hd : Geometry d₁) (hD : Label d₁ D₁)
    (hm : PlaneModel v d₁ D₁ M) (H : WaveGram.Approximation v M S L ψ c C A) (s : List Letter) :
    Cost (orders (regime v M S L ψ c C)) true (fun p => waveNorm (run s (residual A p))) :=
  interpolation (residual_tame hv hd hD hm H) (residual_small H) s

end Corner.WaveBounds
