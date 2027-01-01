module
public import Resonant.PulseJets.Paths
public import Resonant.PulseCover.Result

@[expose] public noncomputable section
namespace Corner.PulseJets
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
open PulseCoeff Up ParamTrace
variable {O : Opens (ℝ × ℝ)} {E₀ : ℝ × ℝ → Field N} {Z₀ : ℝ × ℝ → X B}
  {l : ℕ} {j₀ : ControlLine} {σ : ι → ℝ} {π₀ : ι → ControlLine}
variable (q₀ : PulseCoeff.Selected B v D U V γ ρ Y₀ p a d₀ J₂ A₀ W₀ J)

include q₀ in
theorem reduction (hv : Calibrated v) (hne : D.Nonempty)
    (hu : Reference v B.d D U) (hγ : 0 < γ) (hr : ρ < B.d.r₀)
    {I : ℕ → ℕ} (hi : StrictMono I) (hH : p.H = H ∘ I) (he : p.L = L)
    (hz : FrozenMatch v p B.d D A₀) :
    PulseReduction v B.d D U H L γ ρ Y₀ := by
  obtain ⟨K,hk⟩ := (PulseReal.supported q₀ hv hu hγ).exists
  obtain ⟨T,hT⟩ := hk.exists
  obtain ⟨pwr,hp,hb⟩ := ((eventually_gt_atTop 0).and hT).exists
  obtain ⟨P,ch,hf⟩ := (frozen q₀ hv hu hγ hr hp hb).exists
  exact PulseCover.reduction q₀.toStage hv q₀.label hne hu q₀.exponent hγ hi hH he hf hz ch


end Corner.PulseJets
