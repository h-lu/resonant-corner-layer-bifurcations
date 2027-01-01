module
public import Resonant.TimeJet.Spatial

@[expose] public noncomputable section
namespace Corner.PulseFlow
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 460000
open Physical Nonlinear Folds Reduce Crossing Away Isolate RankOne
open Locality
variable {ι : Type} {R : Regime ι} {i j k n : ℕ}
  {N : ℕ} {B : Base N} {d : Data N} {D : Set (E N)} {U V F G : Family N}
  {φ ψ f g : Field N} {z w q u : X B} {v : Normal}
  {a b c r t s' h κ γ L K ε η : ℝ} {x y : E N}
  {I : ι → ℕ} {α β : ι → ℝ} {Φ Ψ : ι → Field N} {Y W : ι → Family N}
  {H ν : ℕ → ℝ} {J : ℕ → ℕ} {Ψ₀ : ℕ → Field N}
open RingGap Annulus FiniteMean
variable {A₀ W₀ : Past N} {p : Pulses N} {r₀ r₁ : Controls}
  {P : Controls → Field N} {C : Controls → Family N} {Y₀ : Set (Field N)} {m : ℕ} {d₀ J₂ ρ : ℝ}
open Directional Corner.Complement
variable {Ξ : ℕ → Controls → ScalarChart N} {χ : RealChart N} {T pwr : ℝ}
  {μ : Line} {Z₁ X₁ : ℝ → X B} {G₁ : ℝ → Field N}
open PulseLine
variable {τ : ι → ℝ} {e z₀ : ι → X B} {f₀ : ι → RealPath N}
  {δ : ι → ℝ} {u₁ : ι → Controls}
open Mixed
variable {R₀ : Regime ι} {P₁ P₂ : ι → ℝ → X B} {Λ : ι → Line}
variable {hh : Down p.H}
variable {l : ℕ} {Φ₀ : ι → ℝ → Family N} {F₀ : ℝ → Family N}

def SmoothFrame (B : Base N) (R : Regime ι) (f : ι → RealPath N) (P : ℝ) :=
  ∀ l : ℕ, ∀ᶠ i in R.l, ∀ t ∈ times R P i, ∃ φ,
    FieldVariation B.d B.d.closed (TimeJet.sectionField (TimeJet.modes f i) l t) φ

variable {P₀ : ℝ}

lemma admits (hs : SmoothFrame B R f₀ pwr) (hP : pwr ≤ P₀) (l : ℕ) :
    TimeJet.Admits B R P₀ (TimeJet.modes f₀) l := by
  apply over_iff.mpr
  filter_upwards [hs l,R.scale] with i hi hh t ht
  have he := Real.rpow_le_rpow_of_exponent_ge hh.1 hh.2 hP
  exact hi t (Icc_subset_Icc (neg_le_neg he) he (TimeJet.keep_mem ht))

lemma shorter (hh : Down p.H) (ch : Charts B p A₀ Ξ γ T pwr) (hP : pwr ≤ P₀) :
    Charts B p A₀ Ξ γ T P₀ := by
  have h := Separation.paths (B := B) hh ch.1 ch.2
  have s := Separation.shorten h.toPaths hP
  refine ⟨s.power,indexed_iff.mp s.rect,fun k => ?_,fun K hK => ?_⟩
  · obtain ⟨C,hC,he⟩ := s.bounds k
    exact ⟨C,hC,indexed_iff.mp he⟩
  refine ⟨1,one_pos,?_⟩
  filter_upwards [indexed_iff.mp (h.small K),hh.2.2.eventually (Iic_mem_nhds zero_lt_one)] with i hi hs j
  specialize hi j
  have he := Real.rpow_le_rpow_of_exponent_ge (hh.1 i) hs hP
  rw [one_mul]
  exact ⟨hi.1,fun t ht => hi.2 _ (Icc_subset_Icc (neg_le_neg he) he ht)⟩

theorem infinitesimal (q₀ : Prepared B v D U V γ ρ Y₀ p a d₀ J₂ A₀ W₀ J)
    (hv : Calibrated v) (ch : Charts B p A₀ Ξ γ T pwr)
    (hf : SmoothFrame B (indexed q₀.built.1 ControlLine) (track B p A₀ Ξ) pwr) :
    ∀ᶠ P : ℝ in atTop, Infinitesimal B.d p.H P Ξ := by
  have hh := q₀.built.1
  filter_upwards [rapid q₀ hv ch,eventually_ge_atTop pwr] with P hr hp
  have s := (shorter hh ch hp).paths hh
  intro k l K _
  have hd := (TimeJet.smaller (indexed hh ControlLine) P l).eventually
    ((s.eigen l).each l le_rfl).diff
  have hb := TimeJet.rapid s.eigen hr.1 l
  have hw := TimeJet.rapid_spatial s (admits hf hp l) hr.2 k K
  refine ⟨1,one_pos,?_⟩
  filter_upwards [indexed_iff.mp (over_iff.mp hd),indexed_iff.mp (over_iff.mp (hb K)),
    indexed_iff.mp (over_iff.mp hw)] with i hd hb hw t ht r u h₀ h₁
  let j : ControlLine := (⟨r,h₀⟩,⟨u,h₁⟩)
  rw [one_mul]
  exact ⟨(hd j t ht).differentiableAt,hb j t ht,hw j t ht⟩

theorem frozen (q₀ : Prepared B v D U V γ ρ Y₀ p a d₀ J₂ A₀ W₀ J)
    (hv : Calibrated v) (hr : ρ < B.d.r₀) (ch : Charts B p A₀ Ξ γ T pwr)
    (hf : SmoothFrame B (indexed q₀.built.1 ControlLine) (track B p A₀ Ξ) pwr) :
    ∀ᶠ P : ℝ in atTop, Charts B p A₀ Ξ γ T P ∧ Freeze v p B.d D U A₀ γ P Ξ := by
  filter_upwards [infinitesimal q₀ hv ch hf,eventually_ge_atTop pwr] with P hi hp
  have hs := shorter q₀.built.1 ch hp
  exact ⟨hs,PulseLine.freeze q₀ hr hs hi⟩


end Corner.PulseFlow
