module
public import Resonant.Trial.Homogeneous

@[expose] public noncomputable section
namespace Corner.Trial
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Meridian
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {f g w : Wave} {a b x y h c r t C A B ε δ ρ η : ℝ} {n m j i : ℕ}
variable {S : Scale} {P : Strip.Bound S M h} {u : Wave} {l k : ℕ}
open Centers Quartic
variable {σ τ : Bool}
variable {p q : ℝ} {s : ℂ}
variable {e d ξ ζ : Wave} {α β γ μ : ℂ}
variable {R : ℝ} {z : ℝ}


structure Tests (v : Normal) (M : Cylinder) (L : Levels) (ψ : Traveling)
    (R B C b : ℝ) : Prop where
  stable : ∀ᶠ h in 𝓝[>] (0:ℝ), Stable v M h R
  trial : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ n, 0 < n → (∀ σ, |L h n 0 σ| ≤ margin v M*h) →
    ∀ s : ℂ, ‖s‖ = 1 →
    let f := forcing M h (ψ h n 0) s
    ∃ w, Residual v M h (C*rate h) f w ∧ waveNorm w ≤ B ∧ waveNorm f ≤ B ∧
      ‖(b:ℂ) + bracket f w‖ ≤ C*rate h

theorem Tests.onePair (hv : Calibrated v) (hm : ModelSmooth M) (hw : Waves v M L ψ)
    (hb : Bstar v M b) (ht : Tests v M L ψ R B C b) : OnePair v M L ψ := by
  refine ⟨b,hb,fun ε hε => ⟨margin v M,margin_pos hv.a_pos hm,?_⟩⟩
  have hz : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hc := hz.const_mul (margin v M)
  rw [mul_zero] at hc
  filter_upwards [ht.stable,ht.trial,isolate hv hm hw,hc.eventually (ge_mem_nhds zero_lt_one),
    (small_error R B (margin v M) C).eventually (ge_mem_nhds hε)]
    with h hs hp hi hc he n hn ha
  have I := hi n hn ha
  apply full I
  intro s hu
  obtain ⟨w,hw,hw',hf,hd⟩ := hp _ hn ha s hu
  obtain ⟨a,hq,_⟩ := I.one s
  exact ⟨a,hq,(estimate hs I ha hc hq hw hw' hf hd).trans he⟩


end Corner.Trial
