module
public import Resonant.SlowScale.Rebase

@[expose] public noncomputable section
namespace Corner.SlowScale
open Set Filter Topology MeasureTheory Metric
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 450000
open MovingJet RadialJet BlockSpeed
variable {k n m j l : ℕ} {x y u w : E k} {Φ Ψ : E k → ℝ} {F G Q : E k → E k}
    {a b c d s t r A B C H ε δ η ρ p : ℝ} {J K : E k →L[ℝ] E k} {tor : Bool}
open Away Isolate
variable {ι κ : Type} {R : Regime ι} {S : Regime κ} {f g q : ι → ℝ}
  {v₀ : ι → E k} {b₀ : Bool} {i₀ : κ → ι}

lemma Slow.sqrt (hf : Slow R f) : Slow R (fun i => Real.sqrt (f i)) := by
  apply ((Slow.const R 1).add hf.abs).mono
  refine Eventually.of_forall fun i => ?_
  rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  refine (Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩).trans (le_abs_self _)
  nlinarith [abs_nonneg (f i),le_abs_self (f i)]

lemma Slow.div (hf : Slow R f) (hg : Slow R (fun i => (g i)⁻¹)) :
    Slow R (fun i => f i / g i) := by
  simpa only [div_eq_mul_inv] using hf.mul hg

lemma Slow.lt (hf : Slow R f) (hg : Slow R (fun i => (g i)⁻¹))
    (hp : ∀ᶠ i in R.l, 0 < g i) : ∀ᶠ i in R.l, R.h i * f i < g i := by
  filter_upwards [hp,(hf.mul hg).small one_pos] with i hi he
  rwa [← div_lt_one hi,div_eq_mul_inv,mul_assoc]

lemma small_lt (hf : Cost R true f) (hg : Cost R false (fun i => (g i)⁻¹))
    (hp : ∀ᶠ i in R.l, 0 < g i) : ∀ᶠ i in R.l, |f i| < g i := by
  filter_upwards [hp,(flat_zero (hf.mul hg)).abs.eventually (gt_mem_nhds
    (by norm_num : |(0:ℝ)| < 1))] with i hi hh
  rw [← div_lt_one hi,div_eq_mul_inv]
  rwa [abs_mul,abs_of_pos (inv_pos.mpr hi)] at hh

lemma flat_abs (hf : Cost R true f) : Cost R true (fun i => |f i|) := by
  unfold Cost at hf ⊢
  simpa only [Real.norm_eq_abs,abs_abs] using hf

lemma norm_cost {Y : Type} [NormedAddCommGroup Y] {u : ι → Y} (hu : Cost R b₀ u) :
    Cost R b₀ (fun i => ‖u i‖) := by
  unfold Cost at hu ⊢
  simpa only [norm_norm] using hu

lemma flat_small (hf : Cost R true f) : ∀ᶠ i in R.l, |f i| < R.h i := by
  simpa using slow_bound one_pos hf

lemma self_slow (R : Regime ι) : Slow R R.h := by
  apply (Slow.const R 1).mono
  filter_upwards [R.scale] with i hi
  rw [abs_of_pos hi.1,abs_one]
  exact hi.2

end Corner.SlowScale
