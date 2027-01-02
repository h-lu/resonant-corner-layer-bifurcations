module
public import Resonant.Minimum.Identity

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

structure Estimates (hh : Down p.H) (Ξ : ℕ → Controls → ScalarChart N)
    (g y c : ℕ → Controls → Line) : Prop where
  first : Track hh g
  second : Track hh y
  third : Track hh c
  eigen : Track hh (fun i r => (Ξ i r).b)
  tiny : Control.Rapid p.H (fun i r => (p.nu i)⁻¹ * (Ξ i r).b 0)
  exact_formula : ∃ σ G, Control.Cubic hh p.nu σ G ∧ Formula p Ξ g y c σ G

lemma estimates (q : PulsePrep.Stage v B.d D U V γ ρ Y₀ p a d₀ J₂ A₀ W₀)
    (hv : Calibrated v) (hl : Label B.d D) (hu : Reference v B.d D U)
    (hL : 0 < p.L) (hγ : 0 < γ) (ch : Charts B p A₀ Ξ γ T₀ pwr)
    (hf : Freeze v p B.d D U A₀ γ p₀ Ξ)
    (ho : CoreOrigin B p A₀ Ξ κ q.built.1) (hm : Matches B p A₀ Ξ κ) :
    Estimates (p := p) q.built.1 Ξ (direct B p A₀ Ξ) (projection B p A₀ Ξ) (quadratic B p A₀ Ξ) := by
  obtain ⟨h₁,h₂,h₃⟩ := tracks q.built.1 ch (forcing q hv hl hu hL hγ ch)
  exact ⟨h₁,h₂,h₃,eigen_track ch q.built.1,eigen_small q.built.1 hf,
    expansion q hv hl hu hL hγ ch hf ho hm⟩

lemma regular_cubic (hc : Control.Cubic hh p.nu σ G₁) :
    Control.Regular (fun i r t => σ i^3*G₁ i r t) := by
  filter_upwards [hc.regular.regular] with i hi r u hr hu
  filter_upwards [hi r u hr hu] with a ha
  by_cases hz : σ i = 0
  · simp only [hz,zero_pow (by decide : 3 ≠ 0),zero_mul]
    exact contDiffAt_const
  have he : ContDiffAt ℝ ∞ (fun t => G₁ i (move r u a) (σ i*t)) (0 / σ i) := by
    rw [zero_div]; exact ha
  have hs := he.comp (f := fun t => t / σ i) 0 (contDiffAt_id.div_const _)
  have ht : ContDiffAt ℝ ∞ (G₁ i (move r u a)) 0 := by
    simpa only [Function.comp_def,mul_div_cancel₀ _ hz] using hs
  exact (contDiffAt_const (c := σ i^3)).mul ht

namespace Estimates
variable (he : Estimates hh Ξ g₁ y₁ c₁)
include he

lemma eigen_zero : Control.Rapid p.H (fun i r => (Ξ i r).b 0) := by
  refine (he.tiny.mul (nu_small hh).poly hh).congr ?_
  refine Eventually.of_forall fun i _ _ _ _ => Eventually.of_forall fun _ => ?_
  rw [mul_inv_cancel_left₀ (Slope.positive hh i).ne']

lemma regular_sum :
    Track hh (fun i r t => g₁ i r t + (Ξ i r).b t * y₁ i r t + p.nu i*c₁ i r t) :=
  (he.first.add (he.eigen.mul he.second)).add
    ((Track.fixed (nu_small hh).poly hh).mul he.third)

end Estimates


end Corner.Minimum
