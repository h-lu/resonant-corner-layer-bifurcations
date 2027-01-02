module
public import Resonant.Minimum.Leading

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

structure Center (B : Base N) (p : Pulses N) (Ξ : ℕ → Controls → ScalarChart N)
    (a d₀ J₂ : ℝ) : Prop where
  value : Vanishing (fun i r => (Ξ i r).m 0 / (p.S i * (Ξ i r).M₃ B.d 0) - d₀*(r i).1)
  slope : Vanishing (fun i r => deriv (Ξ i r).m 0 / p.nu i + 2*a*J₂*(r i).2)
  curvature : Vanishing (fun i r => iteratedDeriv 2 (Ξ i r).m 0 + 2*a^2)

lemma curvature_limit (he : Estimates hh Ξ g₁ y₁ c₁)
    (hv : Vanishing (fun i r => deriv (Ξ i r).b 0 - 2*a)) :
    Vanishing (fun i r => iteratedDeriv 2 (Ξ i r).m 0 + 2*a^2) := by
  have hr := Fast.of_limit (F := fun i r => deriv (Ξ i r).b 0) (a := 2*a)
    (fun _ hε => hv.real hε) p.H
  have hs := (hv.mul_sub hv hr).mul (Rate.fixed p.H (1/2:ℝ))
  refine ((he.curvature.vanish hh).sub hs).congr ?_
  exact Eventually.of_forall fun i r u _ _ => Eventually.of_forall fun _ => by ring

theorem center (q : PulsePrep.Stage v B.d D U V γ ρ Y₀ p a d₀ J₂ A₀ W₀)
    (hv : Calibrated v) (hl : Label B.d D) (hne : D.Nonempty) (hu : Reference v B.d D U)
    (hL : 0 < p.L) (hγ : 0 < γ) (ch : Charts B p A₀ Ξ γ T₀ pwr)
    (hf : Freeze v p B.d D U A₀ γ p₀ Ξ)
    (ho : CoreOrigin B p A₀ Ξ κ q.built.1) (hm : Matches B p A₀ Ξ κ) :
    Center B p Ξ a d₀ J₂ := by
  have hh := q.built.1
  have he := estimates q hv hl hu hL hγ ch hf ho hm
  have hd : Vanishing (fun i r => PulsePrep.projected p B.d A₀ Ξ i r / p.S i - d₀*(r i).1) :=
    fun _ hε => (Slow.forcing_response q hv B.ok hl hu hL hγ hf hε).mono
      fun _ hi => Bound.real.mpr hi
  have hs := Slope.linear_limit q hv hl hu hL hγ ch hf hne
  have hb : Vanishing (fun i r => deriv (Ξ i r).b 0 - 2*a) :=
    fun _ hε => (Drift.speed_limit q hv hl hu hL hγ hf ch hε).mono fun _ hi => Bound.real.mpr hi
  refine ⟨?_,?_,curvature_limit he hb⟩
  · refine (((normalized_value ch he).vanish hh).add hd).congr ?_
    exact Eventually.of_forall fun i r u _ _ => Eventually.of_forall fun _ => by ring
  · refine ((he.slope.vanish hh).add hs).congr ?_
    filter_upwards [slope_identity ch hh (forcing q hv hl hu hL hγ ch)] with i hi r u hr hu
    filter_upwards [hi r u hr hu] with a ha
    dsimp only at ha
    rw [ha]
    ring


end Corner.Minimum
