module
public import Resonant.Quartic.Unique

@[expose] public noncomputable section
namespace Corner.Quartic
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Crossing Meridian
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {f g w : Wave} {a b x y h c r t C A B ε δ ρ η : ℝ} {n m j i : ℕ}
variable {S : Scale} {P : Strip.Bound S M h} {u : Wave} {l k : ℕ}
open Centers
variable {σ τ : Bool}
variable {p q : ℝ} {s : ℂ}
variable {e d ξ ζ : Wave} {α β γ μ : ℂ}


lemma active (hc : 0 < c) (hε : 0 < ε) (hA : 0 < A) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), h ∈ Ioo 0 ε ∧ h ≤ 1 ∧ A*h ≤ c := by
  filter_upwards [eventually_mem_nhdsWithin,Azimuth.small.eventually (gt_mem_nhds hε),
    Azimuth.small.eventually (gt_mem_nhds zero_lt_one),
    Azimuth.small.eventually (gt_mem_nhds (show 0 < c/A by positivity))] with h hp hh h₁ ha
  exact ⟨⟨hp,hh⟩,le_of_lt h₁,((lt_div_iff₀' hA).mp ha).le⟩

lemma zero_near (hw : |L h n 0 σ| ≤ c) : NearEnergy v M L c h n 0 :=
  ⟨.inr rfl,.inr ⟨σ,hw⟩⟩

lemma momentum (ha : 0 < v.a) (hm : ModelSmooth M) (hw : Waves v M L ψ) (hA : 0 < A) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ n σ, |L h n 0 σ| ≤ A*h →
      Real.sqrt (v.a/2) ≤ meridianK M h n ∧ High h n := by
  obtain ⟨c,hc,C,hC,ε,hε,p,_,hu,_⟩ := hw.2.2
  have ht := drift_pos v M hC
  have hρ := hm.1
  filter_upwards [active hc hε hA,active (show 0 < v.a/2 by positivity) hε
    (show 0 < drift v M C + A by positivity),small_n _ (show 0 < Real.sqrt (v.a/2)/M.ρ by positivity)]
    with h hh hd hn n σ hi
  have hp := hh.1.1
  have he := error (hu _ hh.1).1 hC ⟨hp,hh.2.1⟩ (zero_near (hi.trans hh.2.2)) σ
  rw [energy_eq,Nat.cast_zero,mul_zero,zero_pow (by decide : 2 ≠ 0),add_zero] at he
  have hu' : Real.sqrt (v.a/2) ≤ meridianK M h n := by
    rw [Real.sqrt_le_iff]
    exact ⟨by unfold meridianK; positivity,by linarith [(abs_le.mp he).2,(abs_le.mp hi).1,hd.2.2]⟩
  refine ⟨hu',le_of_not_gt fun h => ?_⟩
  rw [meridianK,mul_right_comm] at hu'
  exact hu'.not_gt ((lt_div_iff₀ hρ).mp (hn n h.le))

def margin (v : Normal) (M : Cylinder) := M.ρ * Real.sqrt (v.a/2) / 8

lemma margin_pos (ha : 0 < v.a) (hm : ModelSmooth M) : 0 < margin v M := by
  have := hm.1
  unfold margin
  positivity

lemma compare_gap (hh : 0 < h) (hm : ModelSmooth M)
    (hn : Real.sqrt (v.a/2) ≤ meridianK M h n) (hi : i ≠ n) :
    8 * (margin v M*h) ≤ |waveCompare v M h i 0 - waveCompare v M h n 0| := by
  have hρ := hm.1
  have he : waveCompare v M h i 0 - waveCompare v M h n 0 =
      (h*M.ρ)^2*((i:ℝ)^2-(n:ℝ)^2) := by
    rw [waveCompare,waveCompare,meridianK,meridianK]
    ring
  rw [he,abs_mul,abs_of_nonneg (sq_nonneg _)]
  have hg := hn.trans (mul_le_mul_of_nonneg_left (Azimuth.distinct hi).2.2
    (show 0 ≤ h*M.ρ by positivity))
  unfold margin
  linarith only [mul_le_mul_of_nonneg_left hg (show 0 ≤ h*M.ρ by positivity)]


end Corner.Quartic
