module
public import Resonant.MeanSpec.Projection

@[expose] public noncomputable section
namespace Corner.MeanSpec
open Set Filter Topology Metric MeasureTheory TopologicalSpace Physical Outside
open Nonlinear Folds Reduce Away Locality MeanZoom
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 440000
variable {N : ℕ} {d : Data N} {B : Base N} {x y z : E N}
  {D Ω T : Set (E N)} {S : Set (Field N)} {U V : Family N}
  {v : Normal} {u w f g φ ψ p q : Field N} {i j k n : ℕ} {a b c h r s t L K : ℝ}
  {ι : Type} {R : Regime ι} {α β : ι → ℝ} {Y W F G P Q : ι → Field N}
  {Λ : Refs N} {A : Corner.Jets N} {δ : Line} {I : ι → ℕ}
variable (H : Bridge R v B S D Λ a δ P Q F G)
include H
lemma Bridge.one_sided (hK : 0 < r) :
    ∀ᶠ i in R.l, ∀ j s t, Ordered B.d (R.h i) (field B P F i) j s →
      Ordered B.d (R.h i) (field B Q G i) j t → s ≤ a → t ≤ s + R.h i^r := by
  filter_upwards [H.left.regular,H.right.regular,H.left.number,R.scale,
    H.transport (r+width N)]
    with i h₁ h₂ hn hp he j s t ho ho' hs
  obtain ⟨A⟩ := resolution B hp.1 h₁.1
  obtain ⟨A'⟩ := resolution B hp.1 h₂.1
  obtain ⟨k,rfl,rfl⟩ := order_succ A ho
  have ht := ordered_unique ho' (order A' k)
  rw [ht]
  exact MeanSpec.compare (V := adjustedField B Q G i) A A' he
    (Real.rpow_pos_of_pos hp.1 _) (Real.rpow_le_one hp.1.le hp.2 hK.le)
    (Real.rpow_le_one hp.1.le hp.2 (width_pos N).le) (Real.rpow_add hp.1 _ _).le hs (hn _ k hs)

lemma Bridge.nearby (K : ℝ) :
    ∀ᶠ i in R.l, Nearby B B (adjustedField B P F i) (adjustedField B Q G i) (R.h i) a (R.h i^K) := by
  have hk : 0 < max K 1 := lt_max_of_lt_right one_pos
  filter_upwards [H.one_sided hk,H.symm.one_sided hk,R.scale]
    with i hi hj hp j s t h₁ h₂ h
  refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_ge hp.1 hp.2 (le_max_left K 1))
  rcases le_total s t with hl|hl
  · rw [min_eq_left hl] at h
    rw [abs_of_nonpos (sub_nonpos.mpr hl)]
    linarith only [hi _ _ _ h₁ h₂ h]
  rw [min_eq_right hl] at h
  rw [abs_of_nonneg (sub_nonneg.mpr hl)]
  linarith only [hj _ _ _ h₂ h₁ h]

lemma Bridge.low_close (K : ℝ) :
    ∀ᶠ i in R.l, LowClose B.d B.d (R.h i) (field B P F i) (field B Q G i) a (R.h i^K) := by
  filter_upwards [H.nearby K,H.left.regular,H.right.regular,R.pos]
    with i hi h₁ h₂ hp
  exact hi.low (resolution B hp h₁.1).some (resolution B hp h₂.1).some



end Corner.MeanSpec
