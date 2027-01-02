module
public import Resonant.ModeLocal.Lift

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

lemma improve (E : Estimates v S M) (H : Large R N)
    (he : ∀ᶠ i in R.l, Equation M (R.h i) (P i) (U i) (Y i))
    (hy : Size R S M d Y) (hk : Size R S M d₁ (cut K₀ Y))
    (hc : Covered R N I₀) (ha : 0 < a)
    (hs : ∀ᶠ i in R.l, Apart (I₀ i) (K₀ i)ᶜ (a*N i))
    (hδ : 0 < δ) (hg : ∀ᶠ i in R.l, ∀ q ∈ I₀ i, δ ≤ |value S M (R.h i) (P i) q|)
    (hu : OnBand R S M d₂ I₀ (source S U)) (hd : d₂ ≤ 9+d₁) :
    Size R S M d₂ (cut I₀ Y) := by
  let J := fun i => (K₀ i)ᶜ
  have ht := (hu.sub ((patch_cost E hk I₀).lower hd)).sub
    (apart E H (hy.project J) (K₀ := J) (Eventually.of_forall fun _ => ModeCut.mem _ _)
      hc ha hs d₂)
  apply OnBand.invert (Y := Y) _ hδ hg
  refine ht.congr ?_
  filter_upwards [he] with i hi w hw
  have hb := hi w
  rw [operator_eq] at hb
  have hz : ⟪w,Strip.patch S M (R.h i) (Y i)⟫_ℂ =
      patching M R (cut K₀ Y) i w + patching M R (cut J Y) i w := by
    conv_lhs => rw [← keep_compl (K₀ i) (Y i),map_add,inner_add_right]
    rfl
  rw [hz] at hb
  unfold source
  linear_combination hb

structure Zone (R : Regime ι) (S : Scale) (M : Cylinder) (P N : ι → ℕ)
    (F : ℝ → ι → Set Meridian.Index) : Prop where
  cover : ∀ t ∈ Ico (0:ℝ) 1, Covered R N (F t)
  apart : ∀ t ∈ Ico (0:ℝ) 1, ∀ s ∈ Ico (0:ℝ) 1, t < s →
    ∃ a > 0, ∀ᶠ i in R.l, Apart (F t i) (F s i)ᶜ (a*N i)
  gap : ∀ t ∈ Ico (0:ℝ) 1, ∃ δ > 0, ∀ᶠ i in R.l, ∀ q ∈ F t i,
    δ ≤ |value S M (R.h i) (P i) q|

variable {F : ℝ → ι → Set Meridian.Index}

lemma Zone.iterate (Z : Zone R S M P N F) (E : Estimates v S M) (H : Large R N)
    (he : ∀ᶠ i in R.l, Equation M (R.h i) (P i) (U i) (Y i))
    (hy : Size R S M d Y)
    (hu : ∀ t ∈ Ico (0:ℝ) 1, OnBand R S M d₂ (F t) (source S U))
    (k : ℕ) (ht : t ∈ Ico (0:ℝ) 1) :
    Size R S M (min d₂ (d+9*k)) (cut (F t) Y) := by
  induction k generalizing t with
  | zero => exact (hy.project (F t)).lower (by omega)
  | succ k ih =>
    obtain ⟨s,hs,h₁⟩ := exists_between ht.2
    have h₂ : s ∈ Ico (0:ℝ) 1 := ⟨ht.1.trans hs.le,h₁⟩
    obtain ⟨a,ha,hb⟩ := Z.apart t ht s h₂ hs
    obtain ⟨δ,hδ,hg⟩ := Z.gap t ht
    exact improve E H he hy (ih h₂) (Z.cover t ht) ha hb hδ hg
      ((hu t ht).lower (min_le_left ..)) (by omega)

lemma Zone.improve (Z : Zone R S M P N F) (E : Estimates v S M) (H : Large R N)
    (he : ∀ᶠ i in R.l, Equation M (R.h i) (P i) (U i) (Y i))
    (hy : Size R S M d Y)
    (hu : ∀ t ∈ Ico (0:ℝ) 1, OnBand R S M d₂ (F t) (source S U)) :
    Size R S M d₂ (cut (F 0) Y) :=
  (Z.iterate E H he hy hu (d₂-d).toNat (left_mem_Ico.mpr zero_lt_one)).lower (by omega)

lemma Zone.separated (Z : Zone R S M P N F) (E : Estimates v S M) (H : Large R N)
    (he : ∀ᶠ i in R.l, Equation M (R.h i) (P i) (U i) (Y i))
    (hy : Size R S M d Y) (hu : Centered R Z₀ U)
    (hs : ∀ t ∈ Ico (0:ℝ) 1, ∃ a > 0, ∀ᶠ i in R.l, Far (F t i) (Z₀ i) (a*N i)) :
    ModeRate.Flat R (fun i => normE M (R.h i) (cut (F 0) Y i)) := by
  intro d₂
  refine Z.improve E H he hy ?_
  intro t ht
  obtain ⟨a,ha,hb⟩ := hs t ht
  exact hu.outside H ha hb S M d₂

end Corner.ModeLocal
