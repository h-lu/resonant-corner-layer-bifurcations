module
public import Resonant.Harmonics.Pairing
public import Resonant.Shear.Exterior

@[expose] public noncomputable section
namespace Corner.Harmonics
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Envelope Falloff
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {F G U V : ℝ → Line} {f g w u : Wave} {v : Normal} {M : Cylinder}
  {i j n m : ℕ} {k h a t z x b C : ℝ} {l : ℤ} {A B D : ℝ → Wave}
  {d e : ℝ → ℂ} {α β : ℂ} {r : Line}


lemma Amplitude.decay (ha : Amplitude A) (ha₀ : 0 < a) (b : ℝ) (j : ℕ) :
    ∃ C > 0, ∀ k ∈ Icc a b, ∀ z x, (1+|z|)^j * ‖A k z x‖ ≤ C * Real.exp (-|z|) := by
  induction ha with
  | wave hf =>
    obtain ⟨C,hC,h⟩ := hf.fast.weight j 1 one_pos
    exact ⟨C,hC,fun _ _ z x => by simpa [toWave] using h x z⟩
  | add _ _ i l =>
    obtain ⟨C,hC,h⟩ := i
    obtain ⟨D,hD,h'⟩ := l
    refine ⟨C+D,by positivity,fun k hk z x => ?_⟩
    simp only [Pi.add_apply,add_mul]
    exact (mul_le_mul_of_nonneg_left (norm_add_le ..) (by positivity)).trans
      ((mul_add ..).le.trans (add_le_add (h k hk z x) (h' k hk z x)))
  | scale hd _ i =>
    obtain ⟨C,hC,h⟩ := i
    obtain ⟨D,hD,h'⟩ := hd.bounded (b := b) ha₀
    refine ⟨D*C,by positivity,fun k hk z x => ?_⟩
    simp only [Pi.smul_apply,smul_eq_mul,norm_mul,mul_left_comm ((1+|z|)^j)]
    rw [mul_assoc _ C]
    exact mul_le_mul (h' k hk) (h k hk z x) (by positivity) hD.le

theorem Amplitude.exterior (ha : Amplitude A) (ha₀ : 0 < a) (b : ℝ) (j n : ℕ) :
    ∃ C > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ k ∈ Icc a b, ∀ z x, Rlog h ≤ |z| →
      (1+|z|)^j * ‖A k z x‖ ≤ C * h^n := by
  obtain ⟨C,hC,h⟩ := ha.decay ha₀ b j
  refine ⟨C,hC,?_⟩
  filter_upwards [Shear.log_exp n] with h' he k hk z x hz
  exact (h _ hk z x).trans (mul_le_mul_of_nonneg_left
    ((Real.exp_le_exp.mpr (neg_le_neg hz)).trans he) hC.le)


end Corner.Harmonics
