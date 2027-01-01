module
public import Resonant.ShellSelect.Exact

@[expose] public noncomputable section
namespace Corner.ShellSelect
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
open Tail ShellUpper

theorem package (s : PulsePrep.Stage v d D U V γ ρ Y p a d₀ J₂ A₀ W₀)
    (hd : Geometry d) (hi : StrictMono I) (hH : p.H = H ∘ I) (hl : p.L = L)
    (hcal : Calibrated v) (hlb : Label d D) (hne : D.Nonempty) (hU : Reference v d D U)
    (hL : 0 < p.L) (hγ : 0 < γ) (hρ : ρ < d.r₀) (hhi : Uniform d p m B)
    (hz : FrozenMatch v p d D A₀)
    (hg : Target.ScaleBounds p Ξ p₀)
    (hu : Control.Interval s.built.1 q (fun i r => (Ξ i r).m))
    (hv : Control.Poly p.H (fun i r => ((Ξ i r).M₃ d 0)⁻¹))
    (hc : ∀ᶠ i in atTop, Target.DataContinuous d (Ξ i) (p.H i^pwr))
    (hm : 2 ≤ m) (hb : 0 < B)
    (hs : ∀ᶠ q in atTop, Responses p d a d₀ J₂ q Ξ)
    (hw : ∀ᶠ q in atTop, Scalars p d D A₀ Ξ B m γ T q)
    (ha : ∀ᶠ q in atTop, RealPaths d.Ω p.H p.L γ T q (pulsePath p d A₀ Ξ) ∧
      Graphs p d A₀ Ξ T q) : Chosen v d D U H L ρ Y := by
  obtain ⟨w,⟨⟨⟨⟨hr,hw'⟩,h⟩,h₁⟩,h₂⟩⟩ :=
    ((((hs.and hw).and ha).and (eventually_gt_atTop p₀)).and (eventually_ge_atTop 1)).exists
  have ha' := fun ε (he : 0 < ε) => Target.asymptotic s.built.1 he hu hr hg hv
  obtain ⟨n,hn,hn'⟩ := ((joint s.built.1 s.built.2.1.1 hm hb h₁ h₂ s.positive
    s.tests.2.2.2.1 s.tests.2.2.2.2.1 hc ha' hr h.1 h.2 hw').and (scales s.built.1 hhi)).exists
  refine ShellSelect.choose (p₀ := cut p n) hcal hd hlb hne hU hL hγ hρ (hi.comp (mono n)) ?_ hl
    (family s.built.2.1 n) s.range (frozen_match hd s.built.2.1 hz n) hn
    (uniform_cut hhi n) hn'
  change p.H ∘ index n = H ∘ I ∘ index n
  rw [hH]
  rfl

end Corner.ShellSelect
