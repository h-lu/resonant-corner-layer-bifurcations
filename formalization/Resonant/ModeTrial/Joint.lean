module
public import Resonant.ModeTrial.Self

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

lemma first_mode (D : Setting v S M L ψ) (h : ModeGap.Along R L N m₀)
    (H : Track R v M N m₀ s) (hne : s ≠ 1/4) (hp : ResolventMoment v (4*s) p₀) :
    Tendsto (fun i => moment v M (R.h i) 0 (sourceW M (R.h i)
      (SlowDemod.wave R ψ N m₀ i))) R.l (𝓝 (density M * p₀)) := by
  have ht : 4*s ≠ 1 := by intro he; apply hne; linarith
  obtain ⟨r,b,hb⟩ := H.first_limit.two D.toEstimates H.bound ht
  exact nonresonant D.toEstimates H.first_limit H.large H.gap₀ (ModeProduct.model D h true) hb
    (mul_nonneg (by norm_num) H.interval.1) ht hp

lemma second_mode (D : Setting v S M L ψ) (h : ModeGap.Along R L N m₀)
    (H : Track R v M N m₀ s) (hne : s ≠ 3/4) (hp : ResolventMoment v (4-4*s) p₀) :
    Tendsto (fun i => moment v M (R.h i) (2*m₀ i) (sourceK M (R.h i)
      (SlowDemod.wave R ψ N m₀ i))) R.l (𝓝 (density M * p₀)) := by
  have ht : 4-4*s ≠ 1 := by intro he; apply hne; linarith
  obtain ⟨r,b,hb⟩ := H.second_limit.zero D.toEstimates H.bound ht
  exact nonresonant D.toEstimates H.second_limit H.large H.gap₂ (ModeProduct.model D h false) hb
    (by linarith [H.interval.2]) ht hp

def Moments (v : Normal) (J₀ : Line) :=
  ∀ t : ℝ, 0 ≤ t → t ≠ 1 → ResolventMoment v t (J₀ t)

def limitB (M : Cylinder) (J₀ : Line) := -density M * (4*J₀ 0+2*J₀ 4)
def limitC (M : Cylinder) (J₀ : Line) (s : ℝ) :=
  -4*density M * (J₀ 0 + J₀ (4*s) + J₀ (4-4*s))

lemma joint_limit (D : Setting v S M L ψ) (h : ModeGap.Along R L N m₀)
    (H : Track R v M N m₀ s) (h₁ : s ≠ 1/4) (h₂ : s ≠ 3/4)
    {J₀ : Line} (hJ : Moments v J₀) :
    Tendsto (fun i => ModeProduct.coeffC v M ψ (R.h i) (N i) (m₀ i)) R.l
      (𝓝 (limitC M J₀ s)) := by
  have hp := zero_mode D h H (hJ 0 le_rfl (by norm_num))
  have hq := first_mode D h H h₁ (hJ _ (by linarith [H.interval.1]) (by
    intro he; apply h₁; linarith))
  have hr := second_mode D h H h₂ (hJ _ (by linarith [H.interval.2]) (by
    intro he; apply h₂; linarith))
  have ht := ((hp.add hq).add hr).const_mul (-4)
  rw [← mul_add,← mul_add,← mul_assoc] at ht
  exact ht

end Corner.ModeTrial
