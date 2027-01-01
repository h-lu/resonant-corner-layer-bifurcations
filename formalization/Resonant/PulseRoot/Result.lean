module
public import Resonant.PulseRoot.Window

@[expose] public noncomputable section
namespace Corner.PulseRoot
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
variable {I : ℕ → ℕ} {m₀ : ℕ} {b₀' : ℝ}

theorem from_physical (s : PulsePrep.Stage v B.d D U V γ ρ Y₀ p a d₀ J₂ A₀ W₀)
    (hv : Calibrated v) (hl : Label B.d D) (hne : D.Nonempty)
    (hu : Reference v B.d D U) (hL : 0 < p.L) (hγ : 0 < γ)
    (hi : StrictMono I) (hH : p.H = H ∘ I) (he : p.L = L)
    (hf : Freeze v p B.d D U A₀ γ p₀ Ξ) (hz : FrozenMatch v p B.d D A₀)
    (ch : Charts B p A₀ Ξ γ T₀ pwr) (hb : 0 < β)
    (hw : ∀ᶠ q in atTop, Minimum.Fits B p A₀ Ξ γ κ θ q β s.built.1)
    (hm : 2 ≤ m₀) (hB : 0 < b₀') (ht : 0 < θ) (htm : θ < m₀)
    (hu' : ∀ᶠ q in atTop, Uniform B p A₀ Ξ κ q)
    (hp : ∀ᶠ q in atTop, PulseArc.PhysicalOn p B.d D A₀ Ξ b₀' m₀ q) :
    PulseReduction v B.d D U H L γ ρ Y₀ := by
  obtain ⟨q,hq,h₁⟩ := (hw.and (eventually_ge_atTop pwr)).exists
  have hc := PulseArc.data s hv hl hu hL hγ (PulseChart.real ch h₁ hq) hf hq
  refine PulseChart.from_windows s hv hl hne hu hL hγ hi hH he hf hz ch hb hw hm hB ht htm ?_
  refine PulseArc.windows hc hw hf ((hw.and hu').mono fun _ h => roots h.1 h.2) ?_
  filter_upwards [hp] with P hP
  filter_upwards [hP] with i hi r hr
  obtain ⟨j,hj⟩ := hi _ hr
  exact ⟨j,hj.count,hj.embeds,hj.exact,hj.signs,hj.fold⟩


end Corner.PulseRoot
