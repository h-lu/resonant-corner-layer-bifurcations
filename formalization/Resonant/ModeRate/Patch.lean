module
public import Resonant.ModeRate.Data

@[expose] public noncomputable section
namespace Corner.ModeRate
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

def patching (M : Cylinder) (R : Regime ι) (Y : ι → graph S.A)
    (i : ι) (w : graph S.A) := ⟪w,Strip.patch S M (R.h i) (Y i)⟫_ℂ

def Covered (R : Regime ι) (N : ι → ℕ) (I : ι → Set Meridian.Index) :=
  ∃ F : ι → Finset ℤ, (∀ᶠ i in R.l, (F i).card ≤ 2*N i+1) ∧
    ∀ᶠ i in R.l, ∀ q ∈ I i, q.2 ∈ F i

lemma Covered.subset (hi : Covered R N I₀) (hs : ∀ᶠ i in R.l, K₀ i ⊆ I₀ i) :
    Covered R N K₀ := by
  obtain ⟨F,hf,hi⟩ := hi
  exact ⟨F,hf,(hi.and hs).mono fun _ h q hq => h.1 q (h.2 hq)⟩

lemma patch_cost (E : Estimates v S M) (hy : Size R S M d Y)
    (I : ι → Set Meridian.Index) : OnBand R S M (9+d) I (patching M R Y) := by
  refine ⟨_,(loss_budget R M).mul hy,?_⟩
  filter_upwards [R.down.eventually (Strip.valid E.smooth),R.down.eventually (E.regular 0)]
    with i hi hj w _
  exact ModePrimitive.bound E.smooth hi hj le_rfl w _

lemma apart (E : Estimates v S M) (H : Large R N)
    (hy : Size R S M d Y) (hw : ∀ᶠ i in R.l, Y i ∈ band S (K₀ i))
    (hc : Covered R N I₀) (ha : 0 < a)
    (hs : ∀ᶠ i in R.l, Apart (I₀ i) (K₀ i) (a*N i)) (d₁ : ℤ) :
    OnBand R S M d₁ I₀ (patching M R Y) := by
  obtain ⟨F,hf,he⟩ := hc
  let k := (d₁-d+1).toNat
  have hb := ((H.shifted ha k).mul (loss_budget R M)).mul hy
  refine ⟨_,(H.cover hf).mul' hb (d := d₁) (by unfold k; omega),?_⟩
  filter_upwards [R.down.eventually (Strip.valid E.smooth),R.down.eventually (E.regular k),
    hw,he,H.pos,hs] with i hi hj hx hf hp hk w hu
  rw [mul_assoc ((F i).card:ℝ)]
  exact ModePrimitive.bundle E.smooth hi hj hu hx hk (mul_pos ha hp) _ hf

end Corner.ModeRate
