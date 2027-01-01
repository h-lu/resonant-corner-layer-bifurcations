module
public import Resonant.ModeTrial.Moment

@[expose] public noncomputable section
namespace Corner.ModeTrial
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Rungs (symbol weight_nn weight_sum mass_sum)
open Rayleigh (energy)
variable {S : Scale} {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {a b c r s h C t D A B ε γ δ η ρ : ℝ} {i j n m k l : ℕ} {σ τ : Bool}
  {u w y x : graph S.A} {p q : Meridian.Index} {I K I₁ I₂ : Set Meridian.Index}
  {f g e : Wave} {α β : ℂ} {z : ℤ} {T : Op S}
open ModeCut
open ModePrimitive (shift Far Apart loss loss_nn)
open SlowEnergy (Thin price price_nn angle)
open SlowSup (Angular Controlled Estimates)
open CubicDecay (Bounded Slow)
open Away (Regime Cost Rate)
variable {f₁ g₁ f₂ g₂ : Wave} {ι : Type} {R : Regime ι} {U V W : ι → Wave}
  {N P : ι → ℕ} {Z₀ Z₁ : ι → ℤ} {X₁ X₂ X₃ : ι → ℝ} {d d₁ d₂ : ℤ}
  {Y Y₁ Y₂ : ι → graph S.A} {I₀ K₀ : ι → Set Meridian.Index}
open ModeSource (spin)
open SlowSup renaming Bound → Budget
open SlowEnergy renaming root → tenth
variable {A₀ A₁ : ι → ℂ} {F₀ F₁ : ι → graph S.A → ℂ}
open ModeRate
open Quartic (Gap)
variable {G : ι → Wave}
open ModeLocal
open ModeRate renaming Flat → Negligible

open ModeShell
variable {m₀ : ι → ℕ} {κ μ ξ : ℝ}
open ModeGap
open ModeSource (spin_zero spin_mul spin_star spin_rapid spin_norm spin_cast)
open SlowSource (rhs partner)
open SlowDemod (envelope)
open Carrier (forcingLine)
open ModeProduct (solve moment)
open Quartic (bracket_add bracket_mul bracket_conj inverse_symm)
variable {F G₀ : Line} {a₀ : ℝ → ℂ} {p₀ : ℝ}

lemma zero_mode (D : Setting v S M L ψ) (h : ModeGap.Along R L N m₀)
    (H : Track R v M N m₀ s) (hp : ResolventMoment v 0 p₀) :
    Tendsto (fun i => moment v M (R.h i) 0 (sourceK M (R.h i)
      (SlowDemod.wave R ψ N m₀ i))) R.l (𝓝 (density M * p₀)) := by
  obtain ⟨r,b,hb⟩ := (zero_limit R v M).zero D.toEstimates H.bound (by norm_num)
  exact nonresonant D.toEstimates (zero_limit R v M) H.large H.gap₀
    (ModeProduct.model D h false) hb le_rfl (by norm_num) hp

lemma both_modes (D : Setting v S M L ψ) (h : ModeGap.Along R L N m₀)
    (H : Track R v M N m₀ s) (hp : ResolventMoment v 4 p₀) :
    Tendsto (fun i => moment v M (R.h i) (2*m₀ i) (sourceW M (R.h i)
      (SlowDemod.wave R ψ N m₀ i))) R.l (𝓝 (density M * p₀)) := by
  obtain ⟨r,b,hb⟩ := H.both_limit.two D.toEstimates H.bound (by norm_num)
  exact nonresonant D.toEstimates H.both_limit H.large H.gap₂
    (ModeProduct.model D h true) hb (by norm_num) (by norm_num) hp

lemma self_limit (D : Setting v S M L ψ) (h : ModeGap.Along R L N m₀)
    (H : Track R v M N m₀ s) (hb : Bstar v M b) :
    Tendsto (fun i => ModeProduct.coeffB v M ψ (R.h i) (N i) (m₀ i)) R.l (𝓝 b) := by
  obtain ⟨p,q,hp,hq,rfl,_⟩ := hb
  have ht := ((zero_mode D h H hp).const_mul (-4)).sub ((both_modes D h H hq).const_mul 2)
  rw [show -4*(density M*p)-2*(density M*q) = -density M*(4*p+2*q) by ring] at ht
  exact ht

lemma convergence (D : Setting v S M L ψ) (hb : Bstar v M b) :
    ∀ ε > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ n m, CenterAt L h n m →
      |ModeProduct.coeffB v M ψ h n m - b| ≤ ε := by
  intro ε hε
  apply all_centers D
  intro R _ N m₀ s h H
  filter_upwards [Metric.tendsto_nhds.mp (self_limit D h H hb) ε hε] with i hi
  rw [Real.dist_eq] at hi
  exact hi.le

end Corner.ModeTrial
