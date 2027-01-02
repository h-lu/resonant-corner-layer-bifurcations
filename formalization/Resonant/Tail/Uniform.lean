module
public import Resonant.Tail.Family

@[expose] public noncomputable section
namespace Corner.Tail
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 400000
variable {N i n k j m : ℕ} {p : Pulses N} {d : Data N} {Ξ : ℕ → Controls → ScalarChart N}
  {v : Normal} {U V : Family N} {D : Set (E N)} {Y : Set (Field N)}
  {a b c x y t ε η ξ δ ν h L q d₀ J₂ pwr γ T ρ p₀ B β : ℝ}
  {H : ℕ → ℝ} {z : Code} {r u : Controls} {A₀ : Past N}
  {F : ℕ → Controls → ℝ → ℂ → ℂ} {hh : Down p.H}
variable {S S' : Set (Data N)} {Z Z' : Directions N} {U' V' : Refs N}
  {W : Corner.Jets N} {χ χb : Line} {g : Field N}

lemma recovery (h : UniformRecovery S U') (hs : S' ⊆ S) : UniformRecovery S' U' := by
  intro M θ ho
  obtain ⟨h₁,h₂⟩ := h M θ ho
  constructor
  · intro B hB
    obtain ⟨C,hC,hc⟩ := h₁ B hB
    exact ⟨C,hC,hc.mono fun _ ht _ he => ht _ (hs he)⟩
  filter_upwards [h₂] with B hB
  obtain ⟨c,hc,he⟩ := hB
  exact ⟨c,hc,he.mono fun _ ht _ ha => ht _ (hs ha)⟩

lemma locality (h : UniformLocalSpectrum S U' V') (hs : S' ⊆ S) :
    UniformLocalSpectrum S' U' V' := by
  obtain ⟨c,hc,r,hr,ha,hb,hd⟩ := h
  refine ⟨c,hc,r,hr,fun _ hi => ha _ (hs hi),fun _ hi _ hj => hb _ (hs hi) _ (hs hj),?_⟩
  intro δ hδ L hL k K hK
  obtain ⟨C,hC,he⟩ := hd δ hδ L hL k K hK
  exact ⟨C,hC,he.mono fun _ ht _ hi _ hj => ht _ (hs hi) _ (hs hj)⟩

lemma common (h : CommonReferences v S Z U' W χ χb b)
    (hs : S' ⊆ S) (hz : ∀ e ∈ S', Z' e ⊆ Z e) :
    CommonReferences v S' Z' U' W χ χb b := by
  refine ⟨?_,fun _ ha => h.2.1 _ (hs ha),fun _ ha _ he => h.2.2 _ (hs ha) _ (hs he)⟩
  filter_upwards [h.1] with t ht e he D hD
  obtain ⟨hu,hw⟩ := ht _ (hs he) D hD
  exact ⟨hu,fun _ hg => hw _ (hz e he hg)⟩

lemma along_small {F : Data N → ℝ} {Y' : Set (Field N)}
    (h : Along d Y F b) (hz : Y' ⊆ Y) : Along d Y' F b :=
  ⟨h.1,fun _ hg => h.2 _ (hz hg)⟩

lemma field_small {F : Data N → Field N} {Y' : Set (Field N)} {L : Field N → ℝ}
    (h : AlongField d Y D F L b) (hz : Y' ⊆ Y) : AlongField d Y' D F L b :=
  ⟨h.1,h.2.1,fun _ hg => h.2.2 _ (hz hg)⟩

lemma bounded (h : BoundedDirections d Y) {Y' : Set (Field N)} (hz : Y' ⊆ Y) :
    BoundedDirections d Y' := by
  refine ⟨fun _ hg => h.1 _ (hz hg),?_⟩
  intro j
  obtain ⟨C,hC,he⟩ := h.2 j
  exact ⟨C,hC,fun _ hg => he _ (hz hg)⟩


end Corner.Tail
