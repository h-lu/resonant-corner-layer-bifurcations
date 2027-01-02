module
public import Resonant.Compare.Counts

@[expose] public noncomputable section
namespace Corner.Compare
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 470000
variable {V f g w φ : Line} {v : Normal} {r s t a b c h q M L R δ ε γ : ℝ}
  {n : ℕ} {j : LineJet}
open Physical Outside Compression Velocity
variable {N : ℕ} {d : Data N} {D : Set (E N)} {x y : E N} {T : Collar d}
  {u ψ : Field N} {U : Family N} {χ η : Line} {B C A c₀ l : ℝ}
variable {ρ : ℝ} {k : Line}
open NormalGap
variable {W : Coeff N} {P Q : Line} {K H : ℝ}
open RayForm
variable {z e ξ ζ : E N} {p m b₀ : Field N} {F G : E N → Line}
open Folds Reduce
variable {B₀ : Base N} {i j k m₀' : ℕ} {f₀ g₀ : Field N}

def Model (v : Normal) (d : Data N) (D : Set (E N)) (U : Family N)
    (W : Coeff N) :=
  ∃ c > 0, ∃ C > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), CompareAt v d D W h c (C*h^2) (U h)

def SurfaceWeyl (v : Normal) (d : Data N) (D : Set (E N)) (W : Coeff N) :=
  (∀ b > 0, ∃ K > 0, ∀ᶠ h in 𝓝[>] (0:ℝ),
    Bracket v d D W h (b*h) (K*h^(1-((N-1 : ℕ) : ℝ)))) ∧
    ∀ ε > 0, ∃ b > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), Bracket v d D W h b (ε * leading v d D h)

theorem complete (hv : Calibrated v) (hd : Geometry d) (hl : Label d D)
    (hu : Reference v d D U)
    (hs : D.Nonempty → Model v d D U W ∧ SurfaceWeyl v d D W) :
    Comparison v d D U W := by
  refine ⟨empty hv hd hl hu,fun hne => ?_⟩
  obtain ⟨⟨c,hc,C,hC,hh⟩,h₁,h₂⟩ := hs hne
  have h₀ : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  refine ⟨⟨c,hc,C,hC,?_⟩,fun b hb => ?_,fun ε hε => ?_⟩
  · filter_upwards [hh,Zoom.smoothN hu.1] with h hh hs
    exact ⟨hh,fun _ he _ he' ht => perturb hd hs.1 he he' ht hh⟩
  · obtain ⟨K,hK,hw⟩ := h₁ (2*b+1) (by positivity)
    have ht : Tendsto (fun h => b*h) (𝓝[>] (0:ℝ)) (𝓝 0) := by
      simpa using h₀.const_mul b
    have ht' : Tendsto (fun h => C*h) (𝓝[>] (0:ℝ)) (𝓝 0) := by
      simpa using h₀.const_mul C
    refine ⟨K,hK,?_⟩
    filter_upwards [hw,hh,Zoom.smoothN hu.1,
      ht.eventually (gt_mem_nhds (show 0 < c/4 by positivity)),
      ht'.eventually (gt_mem_nhds zero_lt_one)] with h hw hh hs ht ht' u he hu'
    have hp := he.1
    have hδ : b*h ∈ Icc 0 (c/4) := ⟨by positivity,le_of_lt ht⟩
    have he' := perturb hd hs.1 he hδ (by rwa [show h*(b*h) = b*h^2 by ring]) hh
    exact bracket hd he (by positivity) (by positivity)
      (by linarith only [mul_lt_mul_of_pos_right (show C*h < 1 from ht') hp]) he' hw
  · obtain ⟨b,hb,hw⟩ := h₂ ε hε
    let δ := min (b/4) (c/4)
    have hp : 0 < δ := by unfold δ; positivity
    have ht : Tendsto (fun h => C*h^2) (𝓝[>] (0:ℝ)) (𝓝 0) := by
      simpa using (h₀.pow 2).const_mul C
    refine ⟨δ,hp,?_⟩
    filter_upwards [hw,hh,Zoom.smoothN hu.1,
      ht.eventually (gt_mem_nhds (show 0 < b/2 by positivity))] with h hw hh hs ht u he hu'
    have he' := perturb hd hs.1 he ⟨hp.le,min_le_right ..⟩ hu' hh
    exact bracket hd he hb (by positivity) (by
      linarith only [show C*h^2 < b/2 from ht,show δ ≤ b/4 from min_le_left ..]) he' hw


end Corner.Compare
