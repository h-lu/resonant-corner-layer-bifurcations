module
public import Resonant.Tail.Joint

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

variable {W₀ : Past N} {I : ℕ → ℕ}

/-- All estimates may be asymptotic on the initial sequence. A single
omission suffices for all codes, both targets and the spectral factor. -/
theorem package (s : PulsePrep.Stage v d D U V γ ρ Y p a d₀ J₂ A₀ W₀)
    (hd : Geometry d) (hi : StrictMono I) (hH : p.H = H ∘ I) (hl : p.L = L)
    (hp : 0 < p₀) (hf : Freeze v p d D U A₀ γ p₀ Ξ) (hz : FrozenMatch v p d D A₀)
    (hg : Target.ScaleBounds p Ξ p₀)
    (hu : Control.Interval s.built.1 q (fun i r => (Ξ i r).m))
    (hv : Control.Poly p.H (fun i r => ((Ξ i r).M₃ d 0)⁻¹))
    (hc : ∀ᶠ i in atTop, Target.DataContinuous d (Ξ i) (p.H i^pwr))
    (hm : 2 ≤ m) (hb : 0 < B) (ht : 0 < T) (htm : T < m)
    (hs : ∀ᶠ q in atTop, Responses p d a d₀ J₂ q Ξ)
    (hw : ∀ᶠ q in atTop, Scalars p d D A₀ Ξ B m γ T q)
    (ha : ∀ᶠ q in atTop, RealPaths d.Ω p.H p.L γ T q (pulsePath p d A₀ Ξ) ∧
      Graphs p d A₀ Ξ T q) : PulseReduction v d D U H L γ ρ Y := by
  obtain ⟨w,⟨⟨⟨⟨hr,hw'⟩,h⟩,h₁⟩,h₂⟩⟩ :=
    ((((hs.and hw).and ha).and (eventually_gt_atTop p₀)).and (eventually_ge_atTop 1)).exists
  have ha' := fun ε (he : 0 < ε) => Target.asymptotic s.built.1 he hu hr hg hv
  obtain ⟨n,hn⟩ := (joint s.built.1 s.built.2.1.1 hm hb h₁ h₂ s.positive
    s.tests.2.2.2.1 s.tests.2.2.2.2.1 hc ha' hr h.1 h.2 hw').exists
  refine ⟨cut p n,I ∘ index n,hi.comp (mono n),?_,hl,family s.built.2.1 n,
    a,d₀,J₂,p₀,s.range,s.tests,hp,s.limit.comp (tends n),lift A₀ n,lift Ξ n,
    freeze hf n,frozen_match hd s.built.2.1 hz n,scale hg n,
    m,hm,B,T,hb,ht,htm,hn,?_⟩
  · change p.H ∘ index n = H ∘ I ∘ index n
    rw [hH]
    rfl
  filter_upwards [eventually_gt_atTop p₀,hs,hw] with w hx hy hz
  exact ⟨hx,responses hy n,Scalars.cut hz n⟩


end Corner.Tail
