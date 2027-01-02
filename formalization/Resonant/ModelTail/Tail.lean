module
public import Resonant.ModelTail.Algebra
public import Resonant.LogTail.Order

@[expose] public noncomputable section
namespace Corner.ModelTail
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {S : Scale} {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {F G : Line} {a b C h z x t k : ℝ} {i j n m l : ℕ} {α β : ℂ}
  {f g u w : Wave} {p q : Plane} {I J : Axis}
open Words
variable {d e : Letter} {s r : List Letter} {P Q : Strip.Field}
variable {y y' : H} {c : ℝ} {T U : Words.Pairing}
open Away
variable {ι : Type} {R : Regime ι} {A D : ι → Words.Pairing}
  {B K : ι → ℝ} {Y W : ι → Wave} {χ : ι → ℂ} {E : ι → Strip.Field}
variable {H₁ H₂ : ι → Wave → ℂ}
variable {δ : ℝ}
open GraphBounds
variable {H₀ : Wave → ℝ} {Z₁ : ι → Wave}


lemma outer_bound (hf : rapidWave f) (hg : rapidWave g) (hc : 0 < c)
    (h₀ : ∀ z x, |z| ≤ c → g z x = 0) (he : ∀ z x, ‖g z x‖ ≤ ‖f z x‖) (n : ℕ) :
    waveNorm g ≤ (c^n)⁻¹ * waveNorm (up n f) := by
  apply wave_mono hg (up_rapid n hf)
  intro z x
  rcases le_total |z| c with hz|hz
  · rw [h₀ z x hz,norm_zero]
    positivity
  rw [← div_eq_inv_mul,le_div_iff₀ (by positivity),mul_comm,up,norm_mul,norm_pow,
    Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul (pow_le_pow_left₀ hc.le hz _) (he z x) (norm_nonneg _) (by positivity)

theorem Local.tail (hy : Local R Y) (hw : ∀ᶠ i in R.l, rapidWave (W i))
    (hc : 0 < c) (h₀ : ∀ᶠ i in R.l, ∀ z x, |z| ≤ c*Rlog (R.h i) → W i z x = 0)
    (he : ∀ᶠ i in R.l, ∀ z x, ‖W i z x‖ ≤ ‖Y i z x‖) :
    Cost R true (fun i => waveNorm (W i)) := by
  obtain ⟨C,hC,K,⟨D,hD,b,hk⟩,hd⟩ := hy.decay
  have hl : Tendsto (fun i => D * R.h i) R.l (𝓝 0) := by simpa using R.zero.const_mul D
  intro L
  filter_upwards [R.pos,R.down.eventually log_pos,hy.rapid,hw,h₀,he,hk,hd,
    hl.eventually (Iic_mem_nhds zero_lt_one),
    R.down.eventually (LogTail.choose_order hC hc (L-b+1))] with i hp ht hi hj hs hu hk' hd' hl' hb
  obtain ⟨n,_,hn⟩ := hb
  have hr := mul_pos hc ht
  rw [Real.norm_of_nonneg (Quartic.wave_nonneg _)]
  refine (outer_bound hi hj hr hs hu n).trans ?_
  refine (mul_le_mul_of_nonneg_left ((hd' n).trans
    (mul_le_mul hn hk'.2 hk'.1 (by positivity))) (by positivity)).trans ?_
  calc
    _ = R.h i ^ (L-b+1) * R.h i ^ b * D := by field_simp
    _ = R.h i ^ L * (D * R.h i) := by
      rw [← Real.rpow_add hp,show L-b+1+b = L+1 by ring,Real.rpow_add_one hp.ne']
      ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) hl'

def Negligible (R : Regime ι) (Y : ι → Wave) :=
  Jets R Y ∧ Cost R true (fun i => waveNorm (Y i))

lemma Negligible.gain (hy : Negligible R Y) (d : Letter) :
    Negligible R (fun i => gen d (Y i)) := by
  refine ⟨hy.1.step d,?_⟩
  apply Cost.of_le (JetPull.sqrt_flat (hy.2.mul (hy.1.cost [d,d])))
  filter_upwards [hy.1.rapid] with i hi
  rw [Real.norm_of_nonneg (Quartic.wave_nonneg _),Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.le_sqrt (Quartic.wave_nonneg _) (mul_nonneg (Quartic.wave_nonneg _)
    (Quartic.wave_nonneg _)) |>.mpr (energy_step hi d)

lemma Negligible.words (hy : Negligible R Y) (s : List Letter) :
    Negligible R (fun i => run s (Y i)) := by
  induction s with
  | nil => exact hy
  | cons d s ih => exact ih.gain d

lemma Negligible.sobolev (hy : Negligible R Y) (n j : ℕ) :
    ∃ K, Cost R true K ∧ ∀ᶠ i in R.l, WaveError (Y i) n j (K i) := by
  obtain ⟨H,hk,he⟩ := SupWave.sobolev n j
  exact ⟨_,hk.small (fun s => (hy.words s).2),hy.1.rapid.mono fun i hi => he hi⟩

end Corner.ModelTail
