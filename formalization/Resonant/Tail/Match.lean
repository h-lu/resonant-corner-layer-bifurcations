module
public import Resonant.Tail.Restrict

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

lemma data_subset (p : Pulses N) (d : Data N) (n : ℕ) :
    Annulus.dataSet (cut p n) d ⊆ Annulus.dataSet p d := by
  rintro _ ⟨r,hr,rfl⟩
  exact ⟨pad n r,box hr n,(data ..).symm⟩

lemma direction_subset (p : Pulses N) (d : Data N) (n : ℕ) :
    Annulus.directions (cut p n) d ⊆ Annulus.directions p d := by
  rintro _ ⟨r,hr,rfl⟩
  exact ⟨pad n r,box hr n,by simp only [data]⟩

theorem frozen_match (hd : Geometry d) (hp : PulseFamily d D U γ ρ Y p)
    (hf : FrozenMatch v p d D A₀) (n : ℕ) :
    FrozenMatch v (cut p n) d D (lift A₀ n) := by
  have hs := data_subset p d n
  have hy := direction_subset p d n
  obtain ⟨_,hb,hm,hg,U',W,χ,χb,b,hu,hr,hl,he⟩ := hf
  refine ⟨Annulus.compact_data hd (family hp n),bounded hb hy,?_,?_,
    U',W,χ,χb,b,restrict_bounds hu hs (fun _ _ => hy),recovery hr hs,locality hl hs,?_⟩
  · intro r u hr hu t ht
    rw [data,data,data,pad_move]
    exact hm _ _ (box hr n) (box hu n) t ht
  · filter_upwards [(tends n).eventually hg] with i hi h ht r hr
    rw [earlier,data,reference]
    exact hi h ht _ (box hr n)
  intro k l K hK
  obtain ⟨C,hC,hb⟩ := he k l K hK
  refine ⟨C,hC,?_⟩
  filter_upwards [(tends n).eventually hb] with i hi h ht
  simp only [reference,data,H_eq]
  exact jet (hi _ ht) n


end Corner.Tail
