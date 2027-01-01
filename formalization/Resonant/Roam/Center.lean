module
public import Resonant.Roam.Normalized

@[expose] public noncomputable section
namespace Corner.Roam
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped ContDiff RealInnerProductSpace NNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 480000
open Physical Up Outside Zoom
variable {N n j k : ℕ} {d : Data N} {S : Set (Data N)} {D : Set (E N)}
  {x y e : E N} {f g u p : Field N} {s r₀ t ε : ℝ}
  {ι : Type} {l : Filter ι} {U : Ultrafilter ι} {A F : ι → Field N} {P : ι → Data N}
  {Φ Ψ : ι → E N → E N} {L : ι → Set (E N)}
  {Λ : ι → Set (E N)} {b a : ι → E N} {r h c : ι → ℝ} {B θ κ C ρ : ℝ} {M : ℕ} {v : Normal}
  {R : Refs N} {Y : Directions N}


lemma central_scale (H : Flow U P d) (hh : Tendsto h U (𝓝[>] 0))
    (ha : ∀ᶠ i in U, a i ∈ (P i).closed) (hg : Limited U (fun i => (P i).q (a i)/h i)) :
    ∃ b y r s, View U P d b h y ∧ Tendsto r U (𝓝 s) ∧
      ∀ᶠ i in U, a i = (P i).atR (b i) (h i*r i) := by
  obtain ⟨K,hK,hg⟩ := hg.bounded
  obtain ⟨S,hs,hp⟩ := H.stream
  obtain ⟨C,_,hc⟩ := Mobile.thickness hs hK
  have ht : ∀ᶠ i in U, 0 < h i := hh.eventually eventually_mem_nhdsWithin
  have hw : ∀ᶠ i in U, a i ∈ Locality.strip (P i) (P i).surface (C*h i) := by
    filter_upwards [ht,hg,hp,ha,hh.eventually hc] with i hi hg hp ha hh
    rw [abs_div,abs_of_pos hi,div_le_iff₀ hi] at hg
    exact hh _ hp _ ha hg
  have hr (i) (hi : a i ∈ Locality.strip (P i) (P i).surface (C*h i)) :
      ∃ x ∈ (P i).surface, ∃ t : ℝ, |t| ≤ C*h i ∧ a i = (P i).atR x t := by
    obtain ⟨x,hx,t,ht,he⟩ := hi
    exact ⟨x,hx,t,abs_le.mpr ht,he⟩
  choose! b hb r hr he using hr
  have h₁ := hw.mono fun i hi => hb i hi
  obtain ⟨y,hy,hy'⟩ := H.surface h₁
  have h₂ : Limited U (fun i => r i/h i) := by
    refine ⟨C,?_⟩
    filter_upwards [hw,ht] with i hi hh
    rw [abs_div,abs_of_pos hh,div_le_iff₀ hh]
    exact hr _ hi
  obtain ⟨s,hs⟩ := h₂.limit
  refine ⟨b,y,_,s,⟨H,h₁,hy',hy,hh⟩,hs,?_⟩
  filter_upwards [hw,ht] with i hi hh
  rw [mul_div_cancel₀ _ hh.ne']
  exact he _ hi

end Corner.Roam
