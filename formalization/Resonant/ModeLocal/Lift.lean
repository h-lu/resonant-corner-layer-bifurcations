module
public import Resonant.ModeRate.Patch

@[expose] public noncomputable section
namespace Corner.ModeLocal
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

def place (S : Scale) (f : Wave) : graph S.A :=
  if hf : rapidWave f then Meridian.lift S hf else 0

lemma placed (S : Scale) (hf : rapidWave f) : place S f = Meridian.lift S hf :=
  dite_eq_left hf

lemma represented (S : Scale) (hf : rapidWave f) : J S.A (place S f) = rep f := by
  rw [placed S hf,J_lift]

lemma size_eq (S : Scale) (M : Cylinder) (h : ℝ) (hf : rapidWave f) :
    normE M h (place S f) = Real.sqrt period * SlowEnergy.size S M h f := by
  rw [placed S hf,SlowEnergy.size_eq _ _ _ hf,mul_div_cancel₀ _ sqrt_period_pos.ne']
  rfl

def Equation (M : Cylinder) (h : ℝ) (m : ℕ) (f : Wave) (u : graph S.A) : Prop :=
  ∀ w, ⟪w,operator S M h m u⟫_ℂ = ⟪J S.A w,rep f⟫_ℂ

lemma equation (hd : Strip.Valid M h) (hs : S.L.potential = v.lower)
    (hf : rapidWave f) (he : CInverse v M h m f g) : Equation M h m f (place S g) := by
  let D := (hd.bound S).data hs m
  have ht := (D.solve (lifted D.scale he.1) (Meridian.mem hf)).mp (D.full_inverse hf he)
  change operator S M h m (Meridian.lift S he.1) = Meridian.dual S (rep f) at ht
  intro w
  rw [placed S he.1,ht,dual_pair]

def Inverse (R : Regime ι) (v : Normal) (M : Cylinder) (P : ι → ℕ) (U W : ι → Wave) :=
  ∀ᶠ i in R.l, CInverse v M (R.h i) (P i) (U i) (W i)

def Gaps (R : Regime ι) (v : Normal) (M : Cylinder) (P : ι → ℕ) :=
  ∀ᶠ i in R.l, Gap v M (R.h i) (P i)

lemma Inverse.rapid (hi : Inverse R v M P U W) : ∀ᶠ i in R.l, rapidWave (W i) :=
  hi.mono fun _ ht => ht.1

lemma Inverse.equation (hi : Inverse R v M P U W) (E : Estimates v S M)
    (hf : ∀ᶠ i in R.l, rapidWave (U i)) :
    ∀ᶠ i in R.l, Equation M (R.h i) (P i) (U i) (place S (W i)) := by
  obtain ⟨_,hg⟩ := E.ground
  filter_upwards [R.down.eventually (Strip.valid E.smooth),hf,hi] with i hd hr he
  exact ModeLocal.equation hd hg.potential hr he

lemma Inverse.size (hi : Inverse R v M P U W) (E : Estimates v S M)
    (hf : Controlled R d U) (hw : Controlled R d W) :
    Size R S M d (fun i => place S (W i)) :=
  ((SlowTrial.inverse_size E hw hf hi).scale sqrt_period_pos.le).congr
    (hi.rapid.mono fun _ hu => size_eq S M _ hu)

lemma Inverse.coarse (hi : Inverse R v M P U W) (E : Estimates v S M)
    (hz : Gaps R v M P) (hf : Controlled R d U) : Controlled R (d-80) W := by
  refine ⟨hi.rapid,((inverse_budget R 8).mul' hf.norm (d := d-80)).mono
    (fun _ => Quartic.wave_nonneg _) ?_⟩
  filter_upwards [R.down.eventually (Strip.valid E.smooth),hf.rapid,hz,hi] with i hd hr hg he
  rw [le_inv_mul_iff₀ (pow_pos hd.hp _)]
  exact hg.bound E.cal hd hr ⟨he.1,he.2.1⟩

lemma exists_inverse (E : Estimates v S M) (hz : Gaps R v M P)
    (hf : ∀ᶠ i in R.l, rapidWave (U i)) : ∃ W, Inverse R v M P U W := by
  have he : ∀ᶠ i in R.l, ∃ w, CInverse v M (R.h i) (P i) (U i) w := by
    obtain ⟨_,hg⟩ := E.ground
    filter_upwards [R.down.eventually (Strip.valid E.smooth),hf,hz] with i hd hi hh
    obtain ⟨w,hw,_⟩ := ((hd.bound S).data hg.potential (P i)).inverse
      (Orbit.regular _ _) hh.regular hi
    exact ⟨w,hw⟩
  refine ⟨fun i => Classical.epsilon (CInverse v M (R.h i) (P i) (U i)),?_⟩
  exact he.mono fun i hi => Classical.epsilon_spec hi

lemma Inverse.energy (hi : Inverse R v M P U W) (E : Estimates v S M)
    (hz : Gaps R v M P) (hf : Controlled R d U) :
    Size R S M (d-80) (fun i => place S (W i)) :=
  hi.size E (hf.lower (by omega)) (hi.coarse E hz hf)

end Corner.ModeLocal
