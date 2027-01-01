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

theorem freeze (hf : Freeze v p d D U A₀ γ p₀ Ξ) (n : ℕ) :
    Freeze v (cut p n) d D U (lift A₀ n) γ p₀ (lift Ξ n) := by
  obtain ⟨he,hg,⟨C,hC,h⟩,hw⟩ := hf
  refine ⟨errors he n,?_,⟨C,hC,?_⟩,?_⟩
  · intro i r hr
    have hz := hg (index n i) _ (box hr n)
    rw [earlier]
    exact ⟨hz.1,fun u hu hh => hz.2 _ (box hu n) (before hh n)⟩
  · filter_upwards [(tends n).eventually h] with i hi
    simp only [data,reference,order,H_eq,lift]
    exact ⟨square hi.1 n,fun _ hr => hi.2 _ (box hr n)⟩
  · intro k l K hK
    obtain ⟨C,hC,hb⟩ := hw k l K hK
    refine ⟨C,hC,?_⟩
    filter_upwards [(tends n).eventually hb] with i hi t ht r u hr hu
    simp only [lift,pad_move]
    exact hi _ ht _ _ (box hr n) (box hu n)

theorem responses (hr : Responses p d a d₀ J₂ q Ξ) (n : ℕ) :
    Responses (cut p n) d a d₀ J₂ q (lift Ξ n) := by
  intro ε hε
  filter_upwards [(tends n).eventually (hr ε hε)] with i hi
  have h₁ := square hi.1 n
  have h₂ := square hi.2.1 n
  simp only [pad_index] at h₁ h₂
  simp only [lift,S_eq,nu_eq,H_eq]
  exact ⟨h₁,h₂,fun t ht => square (hi.2.2 t ht) n⟩

lemma scale (hg : Target.ScaleBounds p Ξ p₀) (n : ℕ) :
    Target.ScaleBounds (cut p n) (lift Ξ n) p₀ := by
  intro l
  obtain ⟨C,hC,hb⟩ := hg l
  refine ⟨C,hC,?_⟩
  filter_upwards [(tends n).eventually hb] with i hi t ht
  exact square (hi _ ht) n


end Corner.Tail
