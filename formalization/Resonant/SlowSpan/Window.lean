module
public import Resonant.SlowSpan.Norm

@[expose] public noncomputable section
namespace Corner.SlowSpan
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Quartic
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {f g w u e : Wave} {a b x y h c r t C A B ε δ ρ η γ z : ℝ} {n m j i k l : ℕ}
  {S : Scale} {σ τ : Bool} {α β : ℂ}

def center (v : Normal) (h : ℝ) (m : ℕ) := (h*m)^2-v.a
def sector (v : Normal) (M : Cylinder) (h : ℝ) (m : ℕ) := band v M h m (center v h m) h

lemma quarter (C : ℝ) : ∀ᶠ h in 𝓝[>] (0:ℝ), C*h^2 ≤ h/4 := by
  have ht : Tendsto (fun h : ℝ => C*h) (𝓝[>] 0) (𝓝 0) := by
    simpa using Azimuth.small.const_mul C
  filter_upwards [eventually_mem_nhdsWithin,ht.eventually
    (ge_mem_nhds (by norm_num : (0:ℝ) < 1/4))] with h hh ht
  change 0 < h at hh
  rw [sq,← mul_assoc]
  exact (mul_le_mul_of_nonneg_right ht hh.le).trans_eq (by ring)

lemma frequency (M : Cylinder) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ n : ℕ, (n:ℝ) ≤ h^(-1/3:ℝ) → (meridianK M h n)^2 ≤ h/4 := by
  have ht : Tendsto (fun h : ℝ => h^(1/3:ℝ)*M.ρ^2) (𝓝[>] 0) (𝓝 0) := by
    simpa [Real.zero_rpow (by norm_num : (1/3:ℝ) ≠ 0)] using
      (Azimuth.small.rpow_const (.inr (by norm_num : (0:ℝ) ≤ 1/3))).mul_const (M.ρ^2)
  filter_upwards [eventually_mem_nhdsWithin,ht.eventually
    (ge_mem_nhds (by norm_num : (0:ℝ) < 1/4))] with h hh ht n hn
  change 0 < h at hh
  have he : h*n ≤ h^(2/3:ℝ) := by
    rw [show (2/3:ℝ) = -1/3+1 by norm_num,Real.rpow_add_one hh.ne',mul_comm]
    exact mul_le_mul_of_nonneg_right hn hh.le
  rw [meridianK,mul_right_comm,mul_pow]
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) he 2) (sq_nonneg _)).trans
  rw [← Real.rpow_mul_natCast hh.le,show (2/3:ℝ)*(2:ℕ) = 1/3+1 by norm_num,
    Real.rpow_add_one hh.ne',mul_right_comm]
  exact (mul_le_mul_of_nonneg_right ht hh.le).trans_eq (by ring)

lemma low_center (ht : M.toroidal = true) (hw : Waves v M L ψ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ (n m : ℕ) σ, (n:ℝ) ≤ h^(-1/3:ℝ) →
      |L h n m σ| ≤ h^9 → |center v h m| ≤ h/2 := by
  obtain ⟨C,_,he⟩ := Azimuth.band ht hw
  filter_upwards [he,frequency M,quarter C,Ioc_mem_nhdsGT one_pos] with h ha hf hc hh n m σ hn hh'
  have hb := (ha n m σ (Quartic.ninth hh hh')).trans hc
  rw [Centers.energy_eq,abs_le] at hb
  rw [center,abs_le]
  constructor <;> linarith only [hb,hf n hn,sq_nonneg (meridianK M h n)]

lemma inclusion (hc : |center v h m| ≤ h/2) (hr : r ≤ h/2) :
    MeridianSpan v M h m r ≤ sector v M h m := by
  apply Submodule.span_le.mpr
  rintro u ⟨a,ha,hu⟩
  exact Submodule.subset_span ⟨a,(abs_sub _ _).trans
    ((add_le_add (ha.trans hr) hc).trans_eq (add_halves h)),hu⟩

end Corner.SlowSpan
