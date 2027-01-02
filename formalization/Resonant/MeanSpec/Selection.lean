module
public import Resonant.MeanSpec.Ordered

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
lemma Bridge.select (hL : 0 < L) :
    ∀ᶠ m in R.l, ∀ i b c, Ordered B.d (R.h m) (field B P F m) i b →
      Ordered B.d (R.h m) (field B Q G m) i c → min b c ≤ a/2 →
      (SeparatedAt B.d (R.h m) (field B P F m) b L ∨ SeparatedAt B.d (R.h m) (field B Q G m) c L) →
      Both B.d B.d (R.h m) (field B P F m) (field B Q G m) a L i b c := by
  filter_upwards [H.nearby (L+1),H.left.regular,H.right.regular,
    R.pos,(R.rpow hL).eventually (Iic_mem_nhds (half_pos H.left.setup.pos)),R.zero.eventually
      (Iic_mem_nhds (by norm_num : (0:ℝ) < 1/4))] with m he h₁ h₂ hp hr hh i b c ho ho' hl hg
  obtain ⟨A⟩ := resolution B hp h₁.1
  obtain ⟨A'⟩ := resolution B hp h₂.1
  have ht : R.h m^(L+1) ≤ R.h m^L/4 := by
    rw [Real.rpow_add_one hp.ne',div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left hh (by positivity)
  rcases hg with h|h
  · exact Locality.select (F := adjustedField B P F m) (G := adjustedField B Q G m) A A' he hr ht ho ho' hl h
  exact (Locality.select (G := adjustedField B P F m) (F := adjustedField B Q G m) A' A he.symm hr ht ho' ho (by rwa [min_comm]) h).symm


structure Aligned (R : Regime ι) (v : Normal) (B : Base N) (S : Set (Field N)) (D : Set (E N))
    (Λ : Refs N) (a : ℝ) (δ : Line) (P Q F G : ι → Field N) (L : ℝ)
    (I : ι → ℕ) (α β : ι → ℝ) (Y W : ι → Field N) : Prop where
  bridge : Bridge R v B S D Λ a δ P Q F G
  order : 0 < L
  event : ∀ᶠ m in R.l,
    Both B.d B.d (R.h m) (field B P F m) (field B Q G m) a L (I m) (α m) (β m) ∧
    Mode B.d (R.h m) (field B P F m) (α m) (Y m) ∧ Mode B.d (R.h m) (field B Q G m) (β m) (W m)


end Corner.MeanSpec
