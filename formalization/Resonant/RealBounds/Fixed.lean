module
public import Resonant.RealBounds.RealPaths

@[expose] public noncomputable section
namespace Corner.RealBounds
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
open scoped ContDiff
open Physical Nonlinear Folds Reduce Crossing Away Isolate RankOne Mixed Turning
variable {ι : Type} {R : Regime ι} {σ x : ι → ℝ} {I : ι → ℕ} {n k : ℕ}
  {N : ℕ} {B : Base N} {U : Family N} {D : Set (E N)} {v : Normal}
  {H : ℕ → ℝ} {J : ℕ → ℕ} {p c K T L A₀ β q : ℝ} {F : ι → Family N} {W : ι → FieldsW N}
  {Φ : ℕ → Family N} {Ψ : ℕ → FieldsW N} {ξ : ι → E N}


def Spectra (B : Base N) (U : Family N) (H : ℕ → ℝ) (J : ℕ → ℕ) (K : ℝ) :=
  fun i => RankOne.continuation B U (J i) (H i) (H i^K)

structure Joint (B : Base N) (U : Family N) (H : ℕ → ℝ) (J : ℕ → ℕ)
    (L A₀ c K T q β p : ℝ) (Φ : ℕ → Family N) (Ψ : ℕ → FieldsW N)
    : Prop extends FamilyBounds B U H J L A₀ c K T q β p Φ Ψ where
  frame : FrameBounds B U (window prepared.down p) Prod.snd (label J) L A₀
  small : Tendsto (curve B U H J K) (window prepared.down p).l (𝓝 0)
  kpos : 0 < K
  power : 5*K < T
  radius : 0 < β
  real : RealPaths B.d.Ω H L A₀ T p (fixedPaths B.d U (charts B U H J K Φ Ψ))

def Extends (d : Data N) (U : Family N) (H : ℕ → ℝ) (L A₀ T p β : ℝ)
    (χ : ℕ → ScalarChart N) (F : ℕ → ℝ → ℂ → ℂ) :=
  ∀ (ι : Type) (f : ℕ → ι → RealPath N), RealPaths d.Ω H L A₀ T p f →
    (∀ i j, (f i j).data 0 = d ∧ (f i j).ref 0 = U ∧ (f i j).graph 0 = (χ i).toRealChart) →
    ∃ X G, (∀ i j, X i j 0 = χ i ∧ G i j 0 = F i) ∧ SpectralPaths H L T p β f X G

lemma Joint.through (s : Joint B U H J L A₀ c K T q β p Φ Ψ)
    (he : Extends B.d U H L A₀ T p β (charts B U H J K Φ Ψ) (Spectra B U H J K)) :
    ThroughChart B.d U H L A₀ T p (charts B U H J K Φ Ψ) :=
  ⟨s.real,β,s.radius,Spectra B U H J K,s.spectrum,he⟩

theorem fixed_paths (hp : Prepared B U H J L A₀ c)
    (hv : Calibrated v) (hl : Label B.d D) (hu : Reference v B.d D U) :
    ∀ᶠ K : ℝ in atTop, ∀ᶠ T : ℝ in atTop, ∀ᶠ β : ℝ in atTop,
      ∃ m > T, ∀ M θ, Orders M θ → m+1 < m₀ M θ →
        ∀ᶠ A in atTop, ∀ᶠ p : ℝ in atTop,
          ∃ q Φ Ψ, Joint B U H J L A₀ c K T q β p Φ Ψ ∧
            ScalarSequence B.d D U H L A₀ A M θ T p (charts B U H J K Φ Ψ) H := by
  filter_upwards [scalar_sequences hp hv hl hu,small_windows hp,eventually_gt_atTop 0] with K hs hk hk'
  filter_upwards [hs,eventually_gt_atTop (5*K)] with T ht hT
  filter_upwards [ht,eventually_gt_atTop 0] with β hb hβ
  obtain ⟨m,hm,h⟩ := hb
  refine ⟨m,hm,fun M θ ho h₁ => ?_⟩
  filter_upwards [h M θ ho h₁] with A ha
  filter_upwards [ha,windows hp hv hl hu,hk] with p hg hf hc
  obtain ⟨q,Φ,Ψ,s,hseq⟩ := hg
  exact ⟨q,Φ,Ψ,⟨s,hf,hc,hk',hT,hβ,real_paths s hv hl hu hf hc hT⟩,hseq⟩

theorem fixed_physical (B : Base N) (hv : Calibrated v) (hl : Label B.d D)
    (hu : Reference v B.d D U) (hi : Isolated B.d U H L A₀ 1) :
    ∃ T₀ > 0, ∀ M θ, Orders M θ → T₀ < m₀ M θ → ∀ᶠ A in atTop, ∀ᶠ p in atTop,
      ∃ T : ℝ, 0 < T ∧ T < m₀ M θ ∧ ∃ χ,
        ScalarSequence B.d D U H L A₀ A M θ T p χ H ∧
        RealPaths B.d.Ω H L A₀ T p (fixedPaths B.d U χ) ∧
        ∃ β > (0:ℝ), ∃ G : ℕ → ℝ → ℂ → ℂ, ∀ᶠ i in atTop, GraphSpectrum B.d U (H i) L T p β (χ i) (G i) := by
  obtain ⟨c,J,hp⟩ := prepare B hv hl hu hi
  obtain ⟨K,hK⟩ := (fixed_paths hp hv hl hu).exists
  obtain ⟨T,hT,h⟩ := (hK.and (eventually_gt_atTop 0)).exists
  obtain ⟨β,⟨m,hm,hb⟩⟩ := hT.exists
  refine ⟨m+1,by linarith,fun M θ ho h₁ => ?_⟩
  filter_upwards [hb M θ ho h₁] with A ha
  filter_upwards [ha] with p he
  obtain ⟨q,Φ,Ψ,s,hs⟩ := he
  exact ⟨T,h,by linarith,charts B U H J K Φ Ψ,hs,s.real,β,s.radius,Spectra B U H J K,s.spectrum⟩

end Corner.RealBounds
