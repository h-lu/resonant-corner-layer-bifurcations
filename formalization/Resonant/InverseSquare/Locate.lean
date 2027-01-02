module
public import Resonant.InverseSquare.Span

@[expose] public noncomputable section
namespace Corner.InverseSquare
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Crossing
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {F : Bool → Line} {f g : Line} {a b x y h c r s t C A B ε δ ρ η : ℝ} {n m j i : ℕ}
open Centers Azimuth
variable {K : Set ℝ} {U : ℝ → Levels} {σ τ : Bool} {l k d q : ℕ}
variable {H : Family}


lemma Roots.small (R : Roots v K U H j C) (ha : 0 < v.a) (hρ : 0 < ρ) (hk : ρ ∈ K)
    (hε : 0 < ε) : ∃ k : ℕ, ∀ n m, k ≤ n+m → ∀ σ,
      H n m σ ρ ∈ Ioo 0 ε ∧ U ρ (H n m σ ρ) n m σ = 0 := by
  obtain ⟨k,hk'⟩ := ref_small ha hρ (show 0 < ε/2 by positivity)
  refine ⟨max j k,fun n m h σ => ?_⟩
  obtain ⟨hh,he,hb⟩ := R.data n m ((le_max_left ..).trans h) σ ρ hk
  have hr := hk' n m ((le_max_right ..).trans h)
  have hn : 0 < normFreq ρ n m := by
    refine lt_of_le_of_ne (Real.sqrt_nonneg _) ?_
    intro h
    have hh' := hr.1
    simp [reference,← h] at hh'
  have hu : H n m σ ρ ≤ 2 * reference v.a ρ n m := by
    rw [reference,← mul_div_assoc,le_div_iff₀ hn]
    exact (div_le_iff₀ (by positivity)).mp hb
  exact ⟨⟨hh,by linarith [hr.2]⟩,he⟩

lemma Roots.locate (R : Roots v K U H j C) (ha : 0 < v.a) (hm : ModelSmooth M)
    (ht : M.toroidal = true) (hk : M.ρ ∈ K) (hw : Waves v M (U M.ρ) ψ) :
    ∃ A > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ n m σ, Hit (U M.ρ) h n m σ →
      |inverse (H n m σ) M.ρ - (h^2)⁻¹| ≤ A*h^6 := by
  obtain ⟨ε,r,B,hc⟩ := control ha hw
  obtain ⟨a,ha',D,_,hD⟩ := bounds ha hm.1 ht hw
  obtain ⟨k,hk'⟩ := R.small ha hm.1 hk hc.interval
  have hr := hc.width
  refine ⟨12/r,by positivity,?_⟩
  filter_upwards [eventually_mem_nhdsWithin,Azimuth.small.eventually (gt_mem_nhds hc.interval),
    small_pow (k := 8) (by decide) (show 0 < r/4 by positivity),hD,
    Azimuth.many (L := U M.ρ) ha' D k] with h hp hε he hd hu n m σ hh
  obtain ⟨hx,hz⟩ := hk' n m (hu hd n m σ hh) σ
  obtain ⟨ht₁,ht₂⟩ := bridge (hc.rises n m (.inl ht) σ) hr he ⟨hp,hε⟩ hx hz hh
  exact square_distance hr hp hx.1 ht₁ ht₂


end Corner.InverseSquare
