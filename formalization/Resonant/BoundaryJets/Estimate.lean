module
public import Resonant.BoundaryJets.Normalized

@[expose] public noncomputable section
namespace Corner.BoundaryJets
open Set Filter Topology Metric MeasureTheory TopologicalSpace TauCeti
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Physical Up Flatten
variable {N : ℕ} {d e : Data N} {x y z a n : E N} {u w f g p q : Field N}
  {i j k : ℕ} {ρ r s t C K ε : ℝ}
open Coast Mobile
variable {B : ℕ → Data N} {P Q F : ℕ → E N → E N} {Φ : E N → E N}
  {X : ℕ → E N} {Y W Z : ℕ → Field N} {b : Bool} {m l : ℕ}
  {M : Motion atTop B d P Q}

lemma tends (h : Reg B Y) {α : ℕ → ℝ} (ha : Tendsto α atTop (𝓝 0))
    (hb : ∀ i, ∀ j ≤ k, SpatialBound (B i).closed (Y i) j (α i)) : Jet B true Y k := by
  refine Jet.of_norm h fun j hj ε hε => ?_
  filter_upwards [ha.eventually (Iic_mem_nhds hε)] with i hi x hx
  rw [magnitude,abs_norm]
  exact (hb i j hj _ hx).trans hi

lemma no_saturation (M : Motion atTop B d P Q) {α : ℕ → ℝ}
    (ha : Tendsto α atTop (𝓝 0)) (h : ∀ i, Saturated (B i) (Y i) k (α i)) : False := by
  have hr : Reg B Y := fun i => (h i).regular
  have h₁ := tends hr ha (k := k) (fun i => (h i).field)
  have h₂ := tends hr.delta ha (k := k) (fun i => (h i).lap)
  have hb : Jet B false Y (k+1) := by
    refine Jet.of_norm hr fun j hj => ?_
    rcases (show j ≤ k ∨ j = k+1 by omega) with hj|rfl
    · exact (h₁.mono hj).norm.weaken
    refine ⟨1,one_pos,Eventually.of_forall fun i x hx => ?_⟩
    rw [magnitude,abs_norm]
    exact (h i).bound _ hx
  have hl := improves M (fun i => (h i).neumann) h₁ hb h₂.weaken (fun _ hl => h₂.mono hl.le)
  obtain ⟨i,hi⟩ := (hl.norm (1/2) (by norm_num)).exists
  obtain ⟨x,hx,he⟩ := (h i).attains
  have he' := hi x hx
  rw [magnitude,abs_norm,he] at he'
  norm_num at he'

/-- One uniform constant per spatial order. No choice of extension away
from the closed domains enters the bound. -/
lemma estimate {S : Set (Data N)} (hs : SmoothCompactData S) (k : ℕ) :
    ∃ K > 0, ∀ d ∈ S, ∀ f C, 0 < C → Input d f k C →
      SpatialBound d.closed f (k+1) (K*C) := by
  by_contra! hh
  have hx (i : ℕ) : ∃ d ∈ S, ∃ f, Saturated d f k ((i:ℝ)+1)⁻¹ := by
    obtain ⟨d,hd,f,C,hC,h,he⟩ := hh (i+1) (by positivity)
    exact ⟨d,hd,normalize (hs.1 _ hd) h hC (by positivity) he⟩
  choose B hb Y hy using hx
  obtain ⟨σ,hσ,d,hd,P,Q,M⟩ := extract hs hb
  have ha : Tendsto (fun i : ℕ => ((i:ℝ)+1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_mono (fun i =>
      le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop)
  exact no_saturation M (Y := Y ∘ σ) (ha.comp hσ.tendsto_atTop) (fun i => hy (σ i))

end Corner.BoundaryJets
