module
public import Resonant.Tail.Uniform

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

lemma composite (h : UniformComposite v S Z U' χ χb b)
    (hs : S' ⊆ S) (hz : ∀ e ∈ S', Z' e ⊆ Z e) :
    UniformComposite v S' Z' U' χ χb b := by
  refine ⟨?_,?_,?_⟩
  · intro i j
    obtain ⟨C,hC,hb⟩ := h.1 i j
    exact ⟨C,hC,hb.mono fun _ ht e he D hd y hy r hr =>
      field_small (ht _ (hs he) D hd y hy r hr) (hz e he)⟩
  · intro i
    obtain ⟨C,hC,hb⟩ := h.2.1 i
    exact ⟨C,hC,hb.mono fun _ ht e he D hd z h₁ n h₂ s h₃ =>
      along_small (ht _ (hs he) D hd z h₁ n h₂ s h₃) (hz e he)⟩
  intro i
  obtain ⟨C,hC,hb⟩ := h.2.2 i
  exact ⟨C,hC,hb.mono fun _ ht e he D hd x hx hr =>
    along_small (ht _ (hs he) D hd x hx hr) (hz e he)⟩

theorem restrict_bounds (h : ReferenceBounds v S Z U' W χ χb b)
    (hs : S' ⊆ S) (hz : ∀ e ∈ S', Z' e ⊆ Z e) :
    ReferenceBounds v S' Z' U' W χ χb b := by
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅,h₆⟩ := h
  refine ⟨common h₀ hs hz,?_,?_,?_,?_,?_,composite h₆ hs hz⟩
  · intro j l K hK
    obtain ⟨C,hC,hb⟩ := h₁ j l K hK
    exact ⟨C,hC,hb.mono fun _ ht e he D hd x hx =>
      field_small (ht _ (hs he) D hd x hx) (hz e he)⟩
  · obtain ⟨c,hc,C,hC,hb⟩ := h₂
    refine ⟨c,hc,C,hC,?_⟩
    filter_upwards [hb] with t ht e he D hd x hx
    have hu := ht _ (hs he) D hd x hx
    exact ⟨hu.1,fun i hi => along_small (hu.2 i hi) (hz e he)⟩
  · intro j l
    obtain ⟨C,hC,hb⟩ := h₃ j l
    exact ⟨C,hC,hb.mono fun _ ht e he D hd x hx =>
      field_small (ht _ (hs he) D hd x hx) (hz e he)⟩
  · intro l j k
    obtain ⟨C,hC,hb⟩ := h₄ l j k
    exact ⟨C,hC,fun e he D hd y hy s =>
      field_small (hb _ (hs he) D hd y hy s) (hz e he)⟩
  intro l i j k
  obtain ⟨C,hC,hb⟩ := h₅ l i j k
  exact ⟨C,hC,hb.mono fun _ ht e he D hd y hy s hr =>
    field_small (ht _ (hs he) D hd y hy s hr) (hz e he)⟩


end Corner.Tail
