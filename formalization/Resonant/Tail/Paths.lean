module
public import Resonant.Tail.Freeze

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

def direction (n : ℕ) (j : ControlLine) : ControlLine :=
  (⟨pad n j.1.val,box j.1.property n⟩,⟨pad n j.2.val,box j.2.property n⟩)

@[simp] lemma along (n : ℕ) (j : ControlLine) (a : ℝ) :
    pad n (alongControl j a) = alongControl (direction n j) a :=
  pad_move _ _ _ _

lemma path (p : Pulses N) (d : Data N) (A₀ : Past N) (Ξ : ℕ → Controls → ScalarChart N)
    (n i : ℕ) (j : ControlLine) :
    pulsePath (cut p n) d (lift A₀ n) (lift Ξ n) i j =
      pulsePath p d A₀ Ξ (index n i) (direction n j) := by
  simp only [pulsePath,lift,data,reference,along]

lemma reindex {P : ℕ → ControlLine → Prop}
    (h : ∀ᶠ i in atTop, ∀ j, P i j) (n : ℕ) :
    ∀ᶠ i in atTop, ∀ j, P (index n i) (direction n j) :=
  ((tends n).eventually h).mono fun _ hi j => hi (direction n j)

lemma real (hr : RealPaths d.Ω p.H p.L γ T q (pulsePath p d A₀ Ξ)) (n : ℕ) :
    RealPaths d.Ω (cut p n).H (cut p n).L γ T q
      (pulsePath (cut p n) d (lift A₀ n) (lift Ξ n)) := by
  simp only [RealPaths,path,H_eq]
  refine ⟨reindex hr.1 n,fun k => ?_,fun K hK => ?_⟩
  · obtain ⟨C,hC,h⟩ := hr.2.1 k
    exact ⟨C,hC,reindex h n⟩
  obtain ⟨C,hC,h⟩ := hr.2.2 K hK
  exact ⟨C,hC,reindex h n⟩

lemma spectral
    (hs : SpectralPaths p.H p.L T q β (pulsePath p d A₀ Ξ)
      (fun i j a => Ξ i (alongControl j a)) (fun i j a => F i (alongControl j a))) (n : ℕ) :
    SpectralPaths (cut p n).H (cut p n).L T q β
      (pulsePath (cut p n) d (lift A₀ n) (lift Ξ n))
      (fun i j a => lift Ξ n i (alongControl j a)) (fun i j a => lift F n i (alongControl j a)) := by
  simp only [SpectralPaths,path,H_eq,lift,along]
  refine ⟨reindex hs.1 n,fun ε hε => reindex (hs.2.1 _ hε) n,fun k => ?_,fun k l => ?_⟩
  · obtain ⟨C,hC,h⟩ := hs.2.2.1 k
    exact ⟨C,hC,reindex h n⟩
  obtain ⟨C,hC,h⟩ := hs.2.2.2 k l
  exact ⟨C,hC,reindex h n⟩


end Corner.Tail
