module
public import Resonant.ModeProduct.Pairings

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

structure Mixed (v : Normal) (M : Cylinder) (h : ℝ) (m : ℕ) (f g : Wave) (δ : ℝ) : Prop where
  first : ‖bracket (solve v M h m g) f‖ ≤ δ
  second : ‖bracket (solve v M h m g) (star g)‖ ≤ δ

lemma separate (N : ι → ℕ) (i : ι) :
    2*(N i:ℝ) ≤ |(twice N i:ℝ)-((0:ι → ℤ) i:ℝ)| ∧
    2*(N i:ℝ) ≤ |(twice N i:ℝ)-(↑(-(twice N i):ℤ):ℝ)| := by
  have hh := Nat.cast_nonneg (α := ℝ) (N i)
  simp only [twice,Pi.zero_apply]
  push_cast
  constructor <;> exact le_trans (by linarith only [hh]) (le_abs_self _)

lemma mixed (E : Estimates v S M) (H : Large R N) (hz : Gaps R v M P)
    (hg : Guard R S M P N (twice N) r b) (hf : Centered R 0 U) (hw : Centered R (twice N) W)
    (a : ℝ) : ∀ᶠ i in R.l, Mixed v M (R.h i) (P i) (U i) (W i) (R.h i ^ a) := by
  have hi := solved_along E hz hw.control.rapid
  have ha := hg.pair E H hz hw hi hf (Eventually.of_forall fun i => (separate N i).1)
  have hb := hg.pair E H hz hw hi hw.conjugate (Eventually.of_forall fun i => (separate N i).2)
  filter_upwards [cost ha a,cost hb a] with i h₁ h₂
  exact ⟨h₁,h₂⟩

lemma cross (D : Setting v S M L ψ) (a : ℝ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ n m, CenterAt L h n m →
      let f := sourceK M h (ψ h n m)
      let g := sourceW M h (ψ h n m)
      Mixed v M h 0 f g (h^a) ∧ Mixed v M h (2*m) f g (h^a) := by
  apply all_centers D
  intro R _ N m₀ s h ht
  have h₁ : Centered R 0 (forcing false M R (SlowDemod.wave R ψ N m₀)) :=
    (model D h false).center
  have h₂ : Centered R (twice N) (forcing true M R (SlowDemod.wave R ψ N m₀)) :=
    (model D h true).center
  obtain ⟨r,b,hg⟩ := ht.first_guard D.toEstimates
  obtain ⟨t,c,ho⟩ := ht.both_limit.two D.toEstimates ht.bound (by norm_num)
  exact (mixed D.toEstimates ht.large ht.gap₀ hg h₁ h₂ a).and
    (mixed D.toEstimates ht.large ht.gap₂ ho.guard h₁ h₂ a)

end Corner.ModeProduct
