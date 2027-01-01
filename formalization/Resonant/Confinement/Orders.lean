module
public import Resonant.Confinement.Approx

@[expose] public noncomputable section
namespace Corner.Confinement
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Quartic Doublet
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {S : Scale} {P : Problem S} {R : Resolution P}
  {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling} {p : PhaseFamily}
  {k i j n m : ℕ} {a b c h s t C K r ε : ℝ} {σ τ : Bool}
  {u w f g e d ξ ζ : Wave} {α β γ μ : ℂ} {Y Z : H}
  {d₁ : Data 2} {D : Set (E 2)}
open Compass
variable {δ ρ : ℝ}
open Corner.Orientation Passage
variable {η κ : ℝ} {G : Strip.Axis → Wave}


lemma narrow (hv : Calibrated v) (hm : ModelSmooth M) (S : Scale) (c A : ℝ)
    {j : ℕ} (hj : 0 < j) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), h^j ≤ 1/8 ∧ A*h^2 ≤ h*speed v M/2 ∧
      Width v M S c h (h^j) (Flux.errorFactor M * (A*h^(j+2))) := by
  have hh : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have h₁ := pos_speed hv hm
  have h₂ := Meridian.positive
  have h₃ : Tendsto (fun h : ℝ => h^j) (𝓝[>] 0) (𝓝 0) := by simpa [hj.ne'] using hh.pow j
  have h₄ : Tendsto (fun h : ℝ => A*h) (𝓝[>] 0) (𝓝 0) := by simpa using hh.const_mul A
  let B := 16*(Flux.errorFactor M*A)^2*(1+(cap S c+1))
  have h₅ : Tendsto (fun h : ℝ => B*h^2) (𝓝[>] 0) (𝓝 0) := by simpa using (hh.pow 2).const_mul B
  filter_upwards [self_mem_nhdsWithin,h₃.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/8)),
    h₄.eventually (ge_mem_nhds (half_pos h₁)),
    h₅.eventually (gt_mem_nhds (show 0 < (speed v M/2)^2 * (period/2) by positivity))]
    with h hp h₆ h₇ h₈
  change 0 < h at hp
  refine ⟨h₆,by linarith [mul_le_mul_of_nonneg_left h₇ hp.le],?_⟩
  have ht := mul_lt_mul_of_pos_left h₈ (show 0 < (h * h^j)^2 by positivity)
  unfold Width
  dsimp only [B] at ht
  rw [pow_add]
  convert ht using 1 <;> ring


end Corner.Confinement
