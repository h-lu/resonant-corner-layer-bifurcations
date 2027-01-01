module
public import Resonant.PulseChart.Error

@[expose] public noncomputable section
namespace Corner.PulseChart
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 460000
open Physical Nonlinear Folds Reduce RankOne Directional Control
variable {N : ℕ} {d : Data N} {D K : Set (E N)} {v : Normal} {U V V₀ : Family N}
  {x y z : E N} {ψ f g φ : Field N} {χ η w : Line} {a b c r s t h C ε : ℝ}
  {H l : ℕ → ℝ} {Ψ : ℕ → Field N} {L γ ρ d₀ J₂ : ℝ}
  {p : Pulses N} {i k n j : ℕ} {m : ℤ}
  {W Y B₀ : Coeff N} {F G Z₀ : E N → Line} 
  {A₀ W₀ : Past N} {Y₀ : Set (Field N)} {p₀ T₀ pwr : ℝ}
  {Ξ : ℕ → Controls → ScalarChart N} {u : Field N} {r₀ r₁ : Controls}
  {B : Base N} {u₀ v₀ w₀ a₀ b₀ z₀ : X B} {Φ : RealChart N}
  {T : Outside.Collar B.d} {M : Annulus.Frame B.d D ρ}
open Isolate Corner.Complement
variable {Z₁ V₁ : ℝ → X B} {μ : Line} {f₀ g₀ : X B}
variable {κ β θ q P Q : ℝ} {hh : Down p.H}
open Corner.Separation
open Pulse
variable {r₂ r₃ : Controls} {Ξ' : ℕ → Controls → ScalarChart N}

def vec (B : Base N) (Ξ : ℕ → Controls → ScalarChart N) (i : ℕ) (r : Controls) :=
  vecD B (Ξ i r).toRealChart

def op (B : Base N) (p : Pulses N) (A₀ : Past N) (Ξ : ℕ → Controls → ScalarChart N)
    (i : ℕ) (r : Controls) :=
  opD B (p.dataAt B.d r) (adjusted p B.d A₀ i r) (Ξ i r).toRealChart (p.H i)

lemma slices (ch : Charts B p A₀ Ξ γ T₀ pwr) (hh : Down p.H) :
    ∀ᶠ i in atTop, ∀ t ∈ timeBox (p.H i) pwr, ∀ r, Box r → AtTime B p A₀ Ξ i r T₀ t := by
  filter_upwards [indexed_iff.mp (ch.paths hh).slices] with i hi t ht r hr
  have hh := (hi (⟨r,hr⟩,⟨r,hr⟩)).self_of_nhds t ht
  simpa only [Function.uncurry_def,pulsePath,alongControl,FiniteMean.move_zero] using! hh

lemma bounded {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℕ → Controls → ℝ → E}
    (h : Tame (indexed hh ControlLine) q 0 (along f)) :
    ∀ᶠ i in atTop, ∀ t ∈ timeBox (p.H i) q, ∃ C, Bound (fun r => f i r t) C := by
  obtain ⟨C,_,he⟩ := (h.each 0 le_rfl).out
  filter_upwards [indexed_iff.mp he] with i hi t ht
  refine ⟨C*p.H i^(-C),fun r hr => ?_⟩
  have hv (u) (hu : Box u) := hi (⟨r,hr⟩,⟨u,hu⟩)
  simp only [Control.along,alongControl,id_eq,iteratedDeriv_zero] at hv
  constructor
  · obtain ⟨_,_,h⟩ := hv r hr
    simpa only [FiniteMean.move_zero] using! (h t ht).1
  intro u hu
  obtain ⟨v,hv,h⟩ := hv u hu
  exact ⟨v t,hv.1 _ ht,(h _ ht).2⟩

structure Inputs (B : Base N) (p : Pulses N) (A₀ : Past N) (Ξ : ℕ → Controls → ScalarChart N)
    (i : ℕ) (T₀ t : ℝ) : Prop where
  slice : ∀ r, Box r → AtTime B p A₀ Ξ i r T₀ t
  eigen : ContinuousOn (fun r => (Ξ i r).b t) cubeSet
  vector : ContinuousOn (fun r => vec B Ξ i r t) cubeSet
  inverse : ContinuousOn (fun r => op B p A₀ Ξ i r t) cubeSet
  error : ContinuousOn (fun r => err B p A₀ i r t) cubeSet

theorem inputs (ch : Charts B p A₀ Ξ γ T₀ pwr) (hh : Down p.H)
    (hf : Freeze v p B.d D U A₀ γ p₀ Ξ) (ha : PulseFamily B.d D U γ ρ Y₀ p) :
    ∀ᶠ i in atTop, ∀ t ∈ timeBox (p.H i) pwr, Inputs B p A₀ Ξ i T₀ t := by
  have h := ch.paths hh
  filter_upwards [slices ch hh,bounded (f := fun i r => (Ξ i r).b) (h.eigen 0),
    bounded (f := vec B Ξ) (h.vector 0),bounded (f := op B p A₀ Ξ) (h.right 0),
    bounded (f := err B p A₀) (h.error 0)] with i hs h₁ h₂ h₃ h₄ t ht
  have hs' := hs t ht
  refine ⟨hs',(h₁ t ht).choose_spec.prefix_cont (i := i) ?_,
    (h₂ t ht).choose_spec.prefix_cont (i := i) ?_,(h₃ t ht).choose_spec.prefix_cont (i := i) ?_,
    (h₄ t ht).choose_spec.with_tail (i := i)
      ((continuousOn_const (c := -timeH (p.H i) t)).smul (lap_continuous ha)) ?_⟩
  · exact fun r s hr hs he => (initial hf hr hs he).eigen (hs' _ hr) (hs' _ hs)
  · exact fun r s hr hs he => (initial hf hr hs he).vector (hs' _ hr) (hs' _ hs)
  · exact fun r s hr hs he => (initial hf hr hs he).inverse (hs' _ hr) (hs' _ hs)
  intro r s hr hs he
  apply ContinuousMap.ext
  intro x
  have hm := (initial hf hr hs he).shift (timeH (p.H i) t)
  exact (residual_lap (hs' _ hr) x).trans (by rw [hm]; exact (residual_lap (hs' _ hs) x).symm)


end Corner.PulseChart
