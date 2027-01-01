module
public import Resonant.Annulus.Bounds
public import Resonant.Annulus.Budget
public import Resonant.Annulus.Trace
@[expose] public noncomputable section
namespace Corner.Annulus
open Set Filter Topology Metric
open scoped ContDiff Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 450000
open MeasureTheory Physical Outside Locality
variable {N : ℕ} {d : Data N} {D : Set (E N)} {x y : E N}
  {v : Normal} {p : Pulses N} {U V : Family N} {g f φ ψ : Field N} {χ χ₁ χ₂ : Line}
  {i j n k J : ℕ} {a b c ρ r s t h C L γ ε K P : ℝ} {T : Collar d}
  {H : ℕ → ℝ} {Y : Set (Field N)} {ι : Type}
open Away Reduce Folds Nonlinear RankOne
variable {R : Regime ι} {B : Base N} {Ψ : ι → Field N} {l : ι → ℝ}
variable {E₀ F₀ Ψ₀ : ℕ → Field N} {J₀ : ℕ} {I : ℕ → ℕ} {Q : Condition}

def costs (H : ℕ → ℝ) (E₀ : ℕ → Field N) (k j i : ℕ) :=
  ∀ x, H i ^ j * ‖iteratedFDeriv ℝ k (E₀ i) x‖ ≤ H i

def admitted (H : ℕ → ℝ) (E₀ F₀ : ℕ → Field N) (n J : ℕ) (B : ℕ → ℕ) (j i : ℕ) :=
  TestField (E₀ i) ∧ TestField (F₀ i) ∧
  ∀ k ≤ n+j, B k ≤ J+j → costs H E₀ k (B k) i ∧ costs H F₀ k (B k) i

lemma prepare (hh : Down H) (h₁ : Tame (centers hh) E₀) (h₂ : Tame (centers hh) F₀)
    (hc : ∀ᶠ i in atTop, HasCompactSupport (E₀ i) ∧ HasCompactSupport (F₀ i)) (n : ℕ) :
    ∃ B : ℕ → ℕ, ∀ᶠ J in atTop, (∀ k ≤ n, B k ≤ J) ∧
      ∀ j, ∀ᶠ i in atTop, admitted H E₀ F₀ n J B j i := by
  have up (E : ℕ → Field N) (k l m : ℕ) (hle : l ≤ m)
      (he : ∀ᶠ i in atTop, costs H E k l i) : ∀ᶠ i in atTop, costs H E k m i := by
    filter_upwards [he,(centers hh).scale] with i hi hp x
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hp.1.le hp.2 hle)
      (norm_nonneg _)).trans (hi x)
  have h (k) : ∃ l, ∀ᶠ i in atTop, costs H E₀ k l i ∧ costs H F₀ k l i := by
    obtain ⟨e,he⟩ := h₁.2 k
    obtain ⟨f,hf⟩ := h₂.2 k
    exact ⟨max e f,(up _ _ _ _ (le_max_left ..) he).and (up _ _ _ _ (le_max_right ..) hf)⟩
  choose B hB using h
  refine ⟨B,?_⟩
  filter_upwards [(eventually_all_finite (finite_Iic n)).mpr
    (fun k _ => eventually_ge_atTop (B k))] with J hJ
  refine ⟨hJ,fun j => ?_⟩
  filter_upwards [h₁.1,h₂.1,hc,(eventually_all_finite (finite_Iic (n+j))).mpr
    (fun k _ => hB k)] with i hg hf hs ht
  exact ⟨⟨hg,hs.1⟩,⟨hf,hs.2⟩,fun k hk _ => ht k hk⟩

def pulses (H : ℕ → ℝ) (J : ℕ) (L : ℝ) (χ₁ χ₂ : Line)
    (Ψ₀ E₀ F₀ : ℕ → Field N) (I : ℕ → ℕ) : Pulses N :=
  ⟨H ∘ I,J,L,χ₁,χ₂,Ψ₀ ∘ I,E₀ ∘ I,F₀ ∘ I⟩

structure Chosen (H : ℕ → ℝ) (E₀ F₀ : ℕ → Field N) (a b ρ ε : ℝ) (n J : ℕ)
    (B I : ℕ → ℕ) : Prop where
  mono : StrictMono I
  start : ∀ k ≤ n, B k ≤ J
  ready : ∀ j, admitted H E₀ F₀ n J B j (I j)
  size : ∀ j, spacing H J a b ρ ε j (history I j) (I j)

theorem choose (hh : Down H) (ha : 0 < a) (hr : 0 < ρ) (he : 0 < ε) (b : ℝ)
    (h₁ : Tame (centers hh) E₀) (h₂ : Tame (centers hh) F₀)
    (hc : ∀ᶠ i in atTop, HasCompactSupport (E₀ i) ∧ HasCompactSupport (F₀ i)) (n : ℕ) :
    ∀ᶠ J in atTop, ∀ Q : Condition, Late Q →
      ∃ B I, Chosen H E₀ F₀ a b ρ ε n J B I ∧ ∀ j, Q j (history I j) (I j) := by
  obtain ⟨B,hB⟩ := prepare hh h₁ h₂ hc n
  filter_upwards [hB] with J hJ Q hq
  obtain ⟨I,hi,h⟩ := diagonal (Q := fun j s i => admitted H E₀ F₀ n J B j i ∧
      spacing H J a b ρ ε j s i ∧ Q j s i) (fun j s =>
    (hJ.2 j).and ((late_spacing hh ha hr he J b j s).and (hq j s)))
  exact ⟨B,I,⟨hi,hJ.1,fun j => (h j).1,fun j => (h j).2.1⟩,fun j => (h j).2.2⟩

end Corner.Annulus
