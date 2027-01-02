module
public import Resonant.Azimuth.Spectrum

@[expose] public noncomputable section
namespace Corner.Azimuth
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Crossing Meridian
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {F : Bool → Line} {f g : Line} {a b x y h c r s t C A B ε δ ρ η : ℝ} {n m j i : ℕ}
variable {S : Scale} {P : Strip.Bound S M h} {u : Wave} {l k : ℕ}
open Centers
variable {σ τ : Bool}


def Hit (L : Levels) (h : ℝ) (n m : ℕ) (σ : Bool) := |L h n m σ| ≤ h^8

lemma small : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) :=
  tendsto_id.mono_left nhdsWithin_le_nhds

lemma small_pow (hk : 0 < k) (hc : 0 < c) : ∀ᶠ h in 𝓝[>] (0:ℝ), h^k < c :=
  ((small.pow k).eventually (gt_mem_nhds (show (0:ℝ)^k < c by
    rw [zero_pow hk.ne']; exact hc)))

lemma narrow (he : LevelLaw v M L c C h) (ht : M.toroidal = true) (hz : betaZero v M = 0)
    (hh : h ∈ Ioc (0:ℝ) 1) (hc : h^8 ≤ c) (hu : Hit L h n m σ) :
    |energy v M n m h| ≤ (C+1)*h^2 := by
  have hn : NearEnergy v M L c h n m := ⟨.inl ht,.inr ⟨σ,le_trans hu hc⟩⟩
  have hb := he.2.2 n m hn σ
  rw [comparison,hz,show avg 0 = 0 by simp [avg],mul_zero,add_zero,abs_sub_comm] at hb
  have hk : h^8 ≤ h^2 := pow_le_pow_of_le_one hh.1.le hh.2 (by decide)
  rw [add_mul,one_mul]
  simpa using (abs_sub_le (energy v M n m h) (L h n m σ) 0).trans
    (add_le_add hb (show |L h n m σ-0| ≤ h^2 by rw [sub_zero]; exact le_trans hu hk))

lemma band (ht : M.toroidal = true) (hw : Waves v M L ψ) :
    ∃ C > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ n m σ, Hit L h n m σ →
      |energy v M n m h| ≤ C*h^2 := by
  have hz := hw.2.1 ht
  obtain ⟨c,hc,C,hC,ε,hε,p,_,he,_⟩ := hw.2.2
  refine ⟨C+1,by positivity,?_⟩
  filter_upwards [eventually_mem_nhdsWithin,small.eventually (gt_mem_nhds hε),
    small.eventually (gt_mem_nhds zero_lt_one),small_pow (k := 8) (by decide) hc]
    with h hp he' h1 hc' n m σ hu
  exact narrow (he _ ⟨hp,he'⟩).1 ht hz ⟨hp,le_of_lt h1⟩ (le_of_lt hc') hu

lemma freq_bounds (hρ : 0 < ρ) (n m : ℕ) :
    min ρ 1 * (↑n+↑m : ℝ) ≤ 2*normFreq ρ n m ∧
    normFreq ρ n m ≤ max ρ 1 * (↑n+↑m : ℝ) := by
  have hs := freq_sq ρ n m
  have hp : 0 ≤ normFreq ρ n m := Real.sqrt_nonneg _
  have hn : ρ*n ≤ normFreq ρ n m := by nlinarith [sq_nonneg (m:ℝ)]
  have hm : (m:ℝ) ≤ normFreq ρ n m := by nlinarith [sq_nonneg (ρ*n)]
  have hu : normFreq ρ n m ≤ ρ*n+m := by
    nlinarith [show (0:ℝ) ≤ ρ*n*m by positivity, show (0:ℝ) ≤ ρ*n+m by positivity]
  rw [mul_add,mul_add,two_mul]
  refine ⟨add_le_add ((mul_le_mul_of_nonneg_right (min_le_left ..) (Nat.cast_nonneg _)).trans hn)
    ?_,hu.trans (add_le_add ?_ ?_)⟩
  · exact (mul_le_of_le_one_left (Nat.cast_nonneg _) (min_le_right ..)).trans hm
  · exact mul_le_mul_of_nonneg_right (le_max_left ..) (Nat.cast_nonneg _)
  exact le_mul_of_one_le_left (Nat.cast_nonneg _) (le_max_right ..)


end Corner.Azimuth
