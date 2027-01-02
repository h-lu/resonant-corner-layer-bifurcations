module
public import Resonant.Slope.Form

@[expose] public noncomputable section
namespace Corner.Slope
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
open Zoom
variable {δ : ℝ}
variable (q : PulsePrep.Stage v B.d D U V γ ρ Y₀ p a d₀ J₂ A₀ W₀)
  (hv : Calibrated v) (hl : Label B.d D) (hu : Reference v B.d D U)
  (hL : 0 < p.L) (hγ : 0 < γ) (ch : Charts B p A₀ Ξ γ T₀ pwr)
  (hf : Freeze v p B.d D U A₀ γ p₀ Ξ)
include q hv hl hu hL hγ ch

include hf

lemma slow_rest :
    Vanishing (fun i r => coefficient B p A₀ Ξ i r (slow B p i) (slow B p i) -
      deriv (Ξ i r).b 0 * Corner.Complement.response B p A₀ Ξ i r) := by
  have hh := q.built.1
  have h₁ := Drift.slow_value q hv hu hL hγ hf ch hl (p.L+2+(N:ℝ))
  have h₂ := Drift.slow_derivative q hv hu hL hγ hf ch hl (p.L+2+(N:ℝ))
  have h₃ := ((Fast.mass_deriv_rate q hv hl hL hf ch).mul h₁ hh).vanish hh (by linarith)
  have h₄ := ((Fast.mass_rate q hv hl hL hf ch).mul (h₂.add h₁) hh).vanish hh (by linarith)
  refine (h₃.add h₄).congr ?_
  refine Eventually.of_forall fun i r u _ _ => Eventually.of_forall fun t => ?_
  rw [coefficient]
  exact add_sub_cancel_right _ _

variable (hne : D.Nonempty)
include hne

theorem slow_limit :
    Vanishing (fun i r => coefficient B p A₀ Ξ i r (slow B p i) (slow B p i) - 2*a*J₂) := by
  have hd : Vanishing (fun i r => deriv (Ξ i r).b 0 - 2*a) :=
    fun _ hε => (Drift.speed_limit q hv hl hu hL hγ hf ch hε).mono fun _ hi => Bound.real.mpr hi
  have hs := fun ε (hε : 0 < ε) => slow_inverse q hv hl hne hu hL hγ hf ch hε
  have hr : Vanishing (fun i r => Corner.Complement.response B p A₀ Ξ i r - J₂) :=
    fun ε hε => (hs ε hε).mono fun _ hi => Bound.real.mpr hi
  refine ((slow_rest q hv hl hu hL hγ ch hf).add
    (hd.mul_sub hr (Fast.of_limit hs p.H))).congr ?_
  exact Eventually.of_forall fun i r u _ _ => Eventually.of_forall fun t => by ring

theorem trial_limit :
    Vanishing (fun i r => coefficient B p A₀ Ξ i r (trial B p i r) (trial B p i r) +
      2*a*J₂*(r i).2) := by
  have hh := q.built.1
  have h₁ := ((Rate.power hh p.D₀).mul (fst_rate p.H) hh).mul
    (Fast.bracket_rate q hv hl hu hL hγ ch hf) hh
  have h₂ := (slow_limit q hv hl hu hL hγ ch hf hne).mul (snd_rate p.H)
  refine ((h₁.vanish hh (by linarith)).sub h₂).congr ?_
  refine Eventually.of_forall fun i r u _ _ => Eventually.of_forall fun t => ?_
  rw [trial_eq]
  ring


end Corner.Slope
