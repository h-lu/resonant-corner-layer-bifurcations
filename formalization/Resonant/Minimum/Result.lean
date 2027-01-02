module
public import Resonant.Minimum.Room

@[expose] public noncomputable section
namespace Corner.Minimum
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
variable {κ θ β : ℝ} {σ : ℕ → ℝ}
open Slope
variable {g₁ y₁ c₁ G₁ : ℕ → Controls → Line} {hh : Down p.H}

theorem Center.responses (hc : Center B p Ξ a d₀ J₂)
    (ht : Control.Interval hh pwr (fun i r => (Ξ i r).m)) :
    ∀ᶠ q : ℝ in atTop, Responses p B.d a d₀ J₂ q Ξ := by
  filter_upwards [ht.window 2 hc.curvature] with q hq ε hε
  filter_upwards [hc.value.real hε,hc.slope.real hε,hq _ hε] with i hi hj hk
  exact ⟨hi,hj,fun t ht => Bound.real.mp (hk t ht)⟩

theorem responses (q : PulsePrep.Stage v B.d D U V γ ρ Y₀ p a d₀ J₂ A₀ W₀)
    (hv : Calibrated v) (hl : Label B.d D) (hne : D.Nonempty)
    (hu : Reference v B.d D U) (hL : 0 < p.L) (hγ : 0 < γ)
    (ch : Charts B p A₀ Ξ γ T₀ pwr) (hf : Freeze v p B.d D U A₀ γ p₀ Ξ)
    (hw : Fits B p A₀ Ξ γ κ T₀ pwr β q.built.1) :
    ∀ᶠ n : ℝ in atTop, Responses p B.d a d₀ J₂ n Ξ :=
  (center q hv hl hne hu hL hγ ch hf (core_origin hw) (match_at_zero hw)).responses
    (on_interval hw)


end Corner.Minimum
