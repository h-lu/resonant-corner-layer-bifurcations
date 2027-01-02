module
public import Resonant.ModeGap.Centers

@[expose] public noncomputable section
namespace Corner.ModeProduct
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

def carrier (σ : Bool) (N : ι → ℕ) : ι → ℤ := if σ then twice N else 0
def forcing (σ : Bool) (M : Cylinder) (R : Regime ι) (U : ι → Wave) :=
  fun i => rhs σ M (R.h i) (U i)
def leading (v : Normal) (M : Cylinder) := tensor (forcingLine v) (Carrier.weight M)

structure Model (R : Regime ι) (v : Normal) (M : Cylinder) (Z : ι → ℤ) (U : ι → Wave) : Prop where
  center : Centered R Z U
  error : Controlled R 3 (fun i => U i - spin (Z i) (leading v M))

lemma spin_mult (M : Cylinder) (h : ℝ) (z : ℤ) (f : Wave) :
    Carrier.mult M h (spin z f) = spin z (Carrier.mult M h f) := by
  funext r x
  simp only [Carrier.mult,spin,mul_left_comm]

lemma rhs_spin (M : Cylinder) (h : ℝ) (z : ℤ) (σ : Bool) (f : Wave) :
    rhs σ M h (spin z f) =
      spin (if σ then 2*z else 0) (rhs σ M h f) := by
  rw [SlowSource.rhs_eq,SlowSource.rhs_eq]
  cases σ
  · change Carrier.mult _ _ (spin z f * star (spin z f)) = spin 0 _
    rw [spin_star,spin_mul,add_neg_cancel,spin_mult]
    rfl
  change Carrier.mult _ _ (spin z f * spin z f) = spin (2*z) _
  rw [spin_mul,spin_mult,two_mul]
  rfl

lemma derived (R : Regime ι) (ψ : Traveling) (N m₀ : ι → ℕ) (M : Cylinder)
    (σ : Bool) (i : ι) :
    forcing σ M R (SlowDemod.wave R ψ N m₀) i =
      spin (carrier σ N i) (forcing σ M R (envelope R ψ N m₀) i) := by
  have he := rhs_spin M (R.h i) (N i:ℤ) σ (envelope R ψ N m₀ i)
  rw [spin_cast,envelope,CubicDecay.tone_cancel] at he
  cases σ <;> exact he

lemma partner_slow (h : Slow R U) (σ : Bool) :
    Slow R (fun i => partner σ (U i)) := by
  cases σ
  · exact h.conjugate
  · exact h

lemma centered (D : SlowDemod.Family v M L ψ c C) (hw : SlowDemod.Window R v M L c N m₀) (σ : Bool) :
    Centered R (carrier σ N) (forcing σ M R (SlowDemod.wave R ψ N m₀)) := by
  refine ⟨forcing σ M R (envelope R ψ N m₀),?_,Eventually.of_forall (derived R ψ N m₀ M σ)⟩
  unfold forcing
  simp only [SlowSource.rhs_eq]
  have hs := SlowDemod.slow D hw
  exact (hs.mul (partner_slow hs σ)).source D.smooth

end Corner.ModeProduct
