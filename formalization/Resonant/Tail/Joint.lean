module
public import Resonant.Tail.Error
public import Resonant.Tail.Match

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

def Scalars (p : Pulses N) (d : Data N) (D : Set (E N)) (A₀ : Past N)
    (Ξ : ℕ → Controls → ScalarChart N) (B : ℝ) (m : ℕ) (γ T q : ℝ) :=
  ∀ ε > 0, ∀ᶠ i in atTop, ∀ r, Box r →
    ScalarWindow (p.dataAt d r) D (adjusted p d A₀ i r) B m 0 (p.H i) p.L γ T q ε (Ξ i r)

def Graphs (p : Pulses N) (d : Data N) (A₀ : Past N) (Ξ : ℕ → Controls → ScalarChart N)
    (T q : ℝ) :=
  ∃ β > (0 : ℝ), ∃ F : ℕ → Controls → ℝ → ℂ → ℂ,
    SpectralPaths p.H p.L T q β (pulsePath p d A₀ Ξ)
      (fun i j t => Ξ i (alongControl j t)) (fun i j t => F i (alongControl j t)) ∧
    ∀ᶠ i in atTop, ∀ r, Box r →
      GraphSpectrum (p.dataAt d r) (adjusted p d A₀ i r) (p.H i) p.L T q β (Ξ i r) (F i r)

lemma Scalars.cut (hs : Scalars p d D A₀ Ξ B m γ T q) (n : ℕ) :
    Scalars (Tail.cut p n) d D (lift A₀ n) (lift Ξ n) B m γ T q := by
  intro ε he
  filter_upwards [(tends n).eventually (hs ε he)] with i hi r hr
  rw [data,reference]
  exact hi _ (box hr n)

theorem joint (hh : Down p.H) (ha : Annuli d D ρ p)
    (hm : 2 ≤ m) (hb : 0 < B) (hp : p₀ < q) (hq : 1 ≤ q)
    (hz : 0 < a) (hd : 0 < d₀) (hj : J₂ ≠ 0)
    (hc : ∀ᶠ i in atTop, Target.DataContinuous d (Ξ i) (p.H i^pwr))
    (ht : ∀ ε > 0, Target.Asymptotic p d Ξ a d₀ J₂ ε)
    (hs : Responses p d a d₀ J₂ q Ξ)
    (hw : RealPaths d.Ω p.H p.L γ T q (pulsePath p d A₀ Ξ))
    (hg : Graphs p d A₀ Ξ T q) (hu : Scalars p d D A₀ Ξ B m γ T q) :
    ∀ᶠ n in atTop, PulseWindows (cut p n) d D (lift A₀ n) (lift Ξ n) a d₀ J₂ γ p₀ B T m := by
  obtain ⟨ε,hε⟩ := exists_between (by positivity : 0 < |J₂|/(4*a))
  obtain ⟨β,hβ,F,hF,hg⟩ := hg
  obtain ⟨e,he,hu⟩ := tolerance hu
  filter_upwards [windows hh ha hq hε.1 hm hb,eventually_all (narrower hh hp),
    solve hh hz hd hj hε (ht _ hε.1) hc,eventually_all hg,eventually_all hu] with n hm hn hl hg hu
  refine ⟨q,hp,ε,hε,hm,hn,responses hs n,hl.1,hl.2,real hw n,β,hβ,lift F n,spectral hF n,
    e ∘ index n,he.comp (tends n),fun i => ⟨(hu i).1,fun r hr => ?_⟩⟩
  dsimp only
  rw [data,reference]
  exact ⟨(hu i).2 _ (box hr n),hg i _ (box hr n)⟩


end Corner.Tail
