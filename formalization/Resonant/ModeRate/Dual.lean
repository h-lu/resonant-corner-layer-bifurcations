module
public import Resonant.ModeRate.High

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

def OnBand (R : Regime ι) (S : Scale) (M : Cylinder) (d : ℤ)
    (I : ι → Set Meridian.Index) (F : ι → graph S.A → ℂ) :=
  ∃ A, Budget R d A ∧ ∀ᶠ i in R.l, ∀ w ∈ band S (I i), ‖F i w‖ ≤ A i * normE M (R.h i) w

def Size (R : Regime ι) (S : Scale) (M : Cylinder) (d : ℤ) (Y : ι → graph S.A) :=
  Budget R d (fun i => normE M (R.h i) (Y i))

def cut (I : ι → Set Meridian.Index) (u : ι → graph S.A) := fun i => keep (I i) (u i)

lemma Size.project (hs : Size R S M d Y) (I : ι → Set Meridian.Index) :
    Size R S M d (cut I Y) :=
  Budget.mono hs (fun _ => nn ..) (Eventually.of_forall fun _ => contract ..)

lemma Size.subset (hs : Size R S M d (cut I₀ Y)) (he : ∀ᶠ i in R.l, K₀ i ⊆ I₀ i) :
    Size R S M d (cut K₀ Y) :=
  Budget.mono hs (fun _ => nn ..) (he.mono fun _ hi => ModeCut.monotone hi _ _ _)

lemma Size.lower (hs : Size R S M d Y) (he : d₁ ≤ d) :
    Size R S M d₁ Y := Budget.lower hs he

lemma OnBand.lower (hf : OnBand R S M d I₀ F₀) (he : d₁ ≤ d) :
    OnBand R S M d₁ I₀ F₀ := by
  obtain ⟨A,ha,hb⟩ := hf
  exact ⟨A,ha.lower he,hb⟩

lemma OnBand.sub (hf : OnBand R S M d I₀ F₀) (hg : OnBand R S M d I₀ F₁) :
    OnBand R S M d I₀ (fun i w => F₀ i w - F₁ i w) := by
  obtain ⟨A,ha,hb⟩ := hf
  obtain ⟨B,hc,hd⟩ := hg
  refine ⟨_,ha.add hc,?_⟩
  filter_upwards [hb,hd] with i hi hj w hw
  rw [add_mul]
  exact (norm_sub_le ..).trans (add_le_add (hi w hw) (hj w hw))

lemma OnBand.congr (hf : OnBand R S M d I₀ F₀)
    (he : ∀ᶠ i in R.l, ∀ w ∈ band S (I₀ i), F₁ i w = F₀ i w) :
    OnBand R S M d I₀ F₁ := by
  obtain ⟨A,ha,hb⟩ := hf
  refine ⟨A,ha,?_⟩
  filter_upwards [he,hb] with i hi hj w hw
  rw [hi _ hw]
  exact hj w hw

lemma OnBand.test (hf : OnBand R S M d I₀ F₀)
    (hw : ∀ᶠ i in R.l, Y i ∈ band S (I₀ i)) (hy : Size R S M d₁ Y)
    (hd : d₂ ≤ d + d₁ := by omega) :
    Budget R d₂ (fun i => ‖F₀ i (Y i)‖) := by
  obtain ⟨A,ha,hb⟩ := hf
  refine (ha.mul' hy hd).mono (fun _ => norm_nonneg _) ?_
  filter_upwards [hb,hw] with i hi hj
  exact hi _ hj

lemma OnBand.invert (hf : OnBand R S M d I₀
      (fun i w => ⟪w,ModeCut.free S M (R.h i) (P i) (Y i)⟫_ℂ))
    (hδ : 0 < δ)
    (he : ∀ᶠ i in R.l, ∀ q ∈ I₀ i, δ ≤ |value S M (R.h i) (P i) q|) :
    Size R S M d (cut I₀ Y) := by
  obtain ⟨A,ha,hb⟩ := hf
  refine (ha.scale (mul_nonneg two_pos.le (gap_pos S hδ).le)).mono (fun _ => nn ..) ?_
  filter_upwards [hb,ha.nn,he] with i hi hj hk
  exact ModeCut.invert hi hj hδ hk

end Corner.ModeRate
