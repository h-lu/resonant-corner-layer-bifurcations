module
public import Resonant.Azimuth.Hit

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


structure Range (L : Levels) (a B h : ℝ) : Prop where
  lower : ∀ n m σ, Hit L h n m σ → a ≤ h * (↑(n+m) : ℝ)
  upper : ∀ n m σ, Hit L h n m σ → h * (↑(n+m+1) : ℝ) ≤ B

lemma bound_freq (ha : 0 < v.a) (hh : h ∈ Ioc (0:ℝ) 1) (hρ : 0 < M.ρ)
    (he : |energy v M n m h| ≤ v.a/2) :
    Real.sqrt (v.a/2) / max M.ρ 1 ≤ h * (↑(n+m) : ℝ) ∧
    h * (↑(n+m+1) : ℝ) ≤ 2 * Real.sqrt (2*v.a) / min M.ρ 1 + 1 := by
  have hp : 0 ≤ h*normFreq M.ρ n m := mul_nonneg hh.1.le (Real.sqrt_nonneg _)
  rw [energy,abs_le] at he
  obtain ⟨hl,hu⟩ := freq_bounds hρ n m
  push_cast
  constructor
  · rw [div_le_iff₀ (by positivity),mul_assoc,mul_comm _ (max M.ρ 1)]
    exact (Real.sqrt_le_iff.mpr ⟨hp,by linarith⟩).trans
      (mul_le_mul_of_nonneg_left hu hh.1.le)
  rw [mul_add h _ 1,mul_one]
  refine add_le_add ?_ hh.2
  rw [le_div_iff₀ (by positivity),mul_assoc,mul_comm _ (min M.ρ 1)]
  refine (mul_le_mul_of_nonneg_left hl hh.1.le).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le (by linarith)) (by norm_num)

lemma bounds (ha : 0 < v.a) (hρ : 0 < M.ρ) (ht : M.toroidal = true) (hw : Waves v M L ψ) :
    ∃ a > 0, ∃ B > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), Range L a B h := by
  obtain ⟨C,hC,hb⟩ := band ht hw
  refine ⟨Real.sqrt (v.a/2) / max M.ρ 1,by positivity,
    2 * Real.sqrt (2*v.a) / min M.ρ 1 + 1,by positivity,?_⟩
  filter_upwards [eventually_mem_nhdsWithin,small.eventually (gt_mem_nhds zero_lt_one),
    small_pow (k := 2) (by decide) (show 0 < v.a/2/C by positivity),hb] with h hp h1 he hu
  have hc : C*h^2 ≤ v.a/2 := ((lt_div_iff₀' hC).mp he).le
  have hd := fun n m σ hh => bound_freq ha (h := h) ⟨hp,le_of_lt h1⟩ hρ
    ((hu n m σ hh).trans hc)
  exact ⟨fun n m σ hh => (hd n m σ hh).1,fun n m σ hh => (hd n m σ hh).2⟩

lemma many (ha : 0 < a) (B : ℝ) (j : ℕ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), Range L a B h → ∀ n m σ, Hit L h n m σ → j ≤ n+m := by
  have he : Tendsto (fun h : ℝ => h*j) (𝓝[>] 0) (𝓝 0) := by simpa using small.mul_const (j:ℝ)
  filter_upwards [eventually_mem_nhdsWithin,he.eventually (gt_mem_nhds ha)]
    with h hp hi hr n m σ hu
  have hj := (lt_of_lt_of_le hi (hr.lower n m σ hu))
  exact le_of_lt (by exact_mod_cast (lt_of_mul_lt_mul_left hj (le_of_lt hp)))


end Corner.Azimuth
