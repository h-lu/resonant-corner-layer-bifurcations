module
public import Resonant.SingularPatch.Positive
public import Resonant.MeanWindow.Isolated
public import Resonant.ShapeGraph.Interval

@[expose] public noncomputable section
namespace Corner.WindowGap
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {v : Normal} {Y : Cylinder} {L : Levels} {ψ : Traveling}
    {N k n m j i M : ℕ} {a b c r s t C A B H p θ ε δ ρ η h x y D : ℝ}
    {d : Data N} {U : Family N} {f : Field N} {σ : Bool}
open Centers MeanWindow SingularPatch

lemma interval (hh : 0 < H) :
    region H p = Icc (timeH H (-(H^p))) (timeH H (H^p)) :=
  (show Continuous (timeH H) by unfold timeH; fun_prop).image_Icc_of_strictMono (increasing hh)

lemma inside (hh : 0 < H) : H ∈ region H p := by
  exact ⟨0,abs_le.mp (by rw [abs_zero]; positivity),by simp [timeH]⟩

lemma displacement (hp : 10 ≤ p) (hh : 0 < H) (hl : H < 1) (ht : t ∈ timeBox H p) :
    |timeH H t - H| ≤ 2*H^11 := by
  have h₀ : |t| ≤ H^10 := (abs_le.mpr ht).trans
    (by simpa using Real.rpow_le_rpow_of_exponent_ge hh hl.le hp)
  have h₁ := Real.abs_exp_sub_one_le (h₀.trans (pow_le_one₀ hh.le hl.le))
  rw [timeH,← mul_sub_one,abs_mul,abs_of_pos hh]
  exact (mul_le_mul_of_nonneg_left (h₁.trans (show 2 * |t| ≤ 2 * H^10 by gcongr)) hh.le).trans_eq (by ring)

lemma time_small (hp : 10 ≤ p) {P : ℝ → Prop} (he : ∀ᶠ t in 𝓝 0, P t) :
    ∀ᶠ H in 𝓝[>] (0:ℝ), ∀ t ∈ timeBox H p, P t := by
  obtain ⟨δ,hδ,h⟩ := Metric.eventually_nhds_iff.mp he
  filter_upwards [eventually_mem_nhdsWithin,Azimuth.small.eventually (gt_mem_nhds zero_lt_one),
    Azimuth.small_pow (k := 10) (by decide) hδ] with H hh hl hδ t ht
  change 0 < H at hh
  have h₀ : H ^ p ≤ H ^ 10 := by
    simpa using Real.rpow_le_rpow_of_exponent_ge hh hl.le hp
  exact h (by rw [Real.dist_eq,sub_zero]; exact ((abs_le.mpr ht).trans h₀).trans_lt hδ)

lemma ratio (hp : 10 ≤ p) :
    ∀ᶠ H in 𝓝[>] (0:ℝ), ∀ x ∈ region H p, H/2 < x ∧ x < 2*H := by
  have hs : ∀ᶠ t in 𝓝 (0:ℝ), Real.exp t ∈ Ioo (1/2:ℝ) 2 :=
    Real.continuous_exp.continuousAt (isOpen_Ioo.mem_nhds (by norm_num))
  filter_upwards [eventually_mem_nhdsWithin,time_small hp hs] with H hH he x hx
  change 0 < H at hH
  obtain ⟨t,ht,rfl⟩ := hx
  have hl := mul_lt_mul_of_pos_left (he t ht).1 hH
  have hu := mul_lt_mul_of_pos_left (he t ht).2 hH
  unfold timeH
  constructor <;> linarith

lemma across (hp : 10 ≤ p) {P : ℝ → Prop} (he : ∀ᶠ h in 𝓝[>] (0:ℝ), P h) :
    ∀ᶠ H in 𝓝[>] (0:ℝ), ∀ x ∈ region H p, P x := by
  obtain ⟨ε,hε,h⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp he)
  filter_upwards [eventually_mem_nhdsWithin,ratio hp,Azimuth.small.eventually
    (gt_mem_nhds (half_pos hε))] with H hp hs hH x hx
  obtain ⟨hl,hu⟩ := hs x hx
  have h₀ : 0 < x := (half_pos hp).trans hl
  exact h (y := x) (by rw [Real.dist_eq,sub_zero,abs_of_pos h₀]; linarith) h₀

end Corner.WindowGap
