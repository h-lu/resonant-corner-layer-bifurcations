module
public import Resonant.Slope.Trial
public import Resonant.Slope.Split
public import Resonant.Control.Rapid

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

omit hu hγ in
lemma small_rest :
    Control.Rapid p.H (fun i r => coefficient B p A₀ Ξ i r (rest B p A₀ 0 i r) (rest B p A₀ 1 i r)) := by
  have hh := q.built.1
  have hr (j : ℕ) : Control.Rapid p.H (rest B p A₀ j) := rest_rate q j
  have hψ := ch.vector hh
  have h₁ := ((hr 0).bilin hψ hh (pair B)).mul (Fast.mass_deriv_rate q hv hl hL hf ch).poly hh
  have h₂ := (((hr 0).bilin (Drift.velocity_poly ch hh) hh (pair B)).add
    ((hr 1).bilin hψ hh (pair B))).mul (Fast.mass_rate q hv hl hL hf ch).poly hh
  have h₃ := (((hr 0).app (ch.inverse hh) hh).bilin (hψ.mul hψ hh) hh (pair B)).mul
    (Drift.slope_poly ch hh) hh
  exact (h₁.add h₂).add h₃

theorem linear_limit (hne : D.Nonempty) :
    Vanishing (fun i r => coefficient B p A₀ Ξ i r (source B p A₀ i r 0)
      (deriv (source B p A₀ i r) 0) / p.nu i + 2*a*J₂*(r i).2) := by
  have h₁ := (small_rest q hv hl hL ch hf).vanish q.built.1
  have h₂ := trial_limit q hv hl hu hL hγ ch hf hne
  refine (h₁.add h₂).congr ?_
  filter_upwards [split q hv hl hu hL hγ ch 0,split q hv hl hu hL hγ ch 1]
    with i hi hj r u hr hw
  filter_upwards [hi r u hr hw,hj r u hr hw] with t ht hv
  simp only [normalized,iteratedDeriv_zero,iteratedDeriv_one] at ht hv
  rw [div_eq_inv_mul,← smul,ht,hv,add,add_assoc]


end Corner.Slope
