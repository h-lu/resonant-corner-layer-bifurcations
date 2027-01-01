module
public import Resonant.RankOne.Inverse

@[expose] public noncomputable section
namespace Corner.RankOne
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 320000
variable {N : ℕ} {d : Data N} {x y : E N} {r C h : ℝ}
open Physical Nonlinear Folds Reduce Crossing Away Isolate
variable {B : Base N} {f g φ ψ : Field N} {u v w p q z : X B} {U F : Family N}
    {a b c k t ε : ℝ} {i j n : ℕ} {b₀ : Line} {V₀ : ℝ → X B}
variable {ι : Type} {R : Regime ι} {H : ℕ → ℝ} {τ : ι → ℝ} {L A₀ : ℝ}
   {I : ι → ℕ} {V₁ P₁ Q₁ W₁ : ι → X B} {α β κ : ι → ℝ} {flat : Bool}

section
variable {Y W : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {T : ι → Y →L[ℝ] W}

lemma test_vector (T : Y →L[ℝ] W) : ∃ u, ‖u‖ ≤ 1 ∧ ‖T‖ ≤ 2*‖T u‖ := by
  rcases eq_or_lt_of_le (norm_nonneg T) with h | h
  · exact ⟨0,by simp,by rw [← h]; positivity⟩
  obtain ⟨x,hx,he⟩ := T.exists_lt_apply_of_lt_opNorm (half_lt_self h)
  exact ⟨x,hx.le,by linarith⟩

lemma operator_cost (hi : ∀ f, Cost R false f → Cost R flat (fun i => T i (f i))) :
    Cost R flat T := by
  choose f hf he using fun i => test_vector (T i)
  refine Cost.of_le (Rate.prod (Rate.const R (show (0:ℝ) ≤ 2 by norm_num))
    (hi f (Cost.of_le (Rate.const R zero_le_one) (Eventually.of_forall hf)))
    (Eventually.of_forall fun _ => norm_nonneg _)) (Eventually.of_forall he)
end

lemma remove_cost (hv : Cost R false V₁) (hw : Cost R flat W₁) :
    Cost R flat (fun i => remove (V₁ i) (W₁ i)) := hw.sub (mult_cost (pair_right hv hw) hv)

lemma multiplier_cost (hp : Cost R false P₁) (ha : Cost R false α) (hv : Cost R false V₁)
    (hw : Cost R flat W₁) :
    Cost R flat (fun i => multiplier (P₁ i) (α i) (V₁ i) (W₁ i)) :=
  (hw.mul_left ((Cost.const R (1:X B)).sub hp)).add
    ((mult_cost (pair_right hv hw) hv).smul (ha.sub (Cost.const R 1)))

structure FamilyLine (R : Regime ι) (P₁ : ι → X B) (α : ι → ℝ) (V₁ : ι → X B)
    (κ : ι → ℝ) : Prop where
  sep : ∀ᶠ i in R.l, IsolatedLine (P₁ i) (α i) (V₁ i) (κ i)
  pot : Cost R false P₁
  level : Cost R false α
  loss : Cost R false κ

namespace FamilyLine
variable (line : FamilyLine R P₁ α V₁ κ)

include line

lemma vec : Cost R false V₁ :=
  fixed_cost line.pot line.level (line.sep.mono fun _ hs => ⟨hs.mode.fixed,hs.mode.unit⟩)

lemma acts (hw : Cost R flat W₁) :
    Cost R flat (fun i => green (P₁ i) (α i) (V₁ i) (W₁ i)) := by
  apply Forced.gain line.pot (remove_cost line.vec hw) _ (line.sep.mono fun _ h => h.solve _)
  apply Cost.of_le ((hw.clm (emb B)).smul line.loss)
  filter_upwards [line.sep] with i hi
  rw [norm_smul,Real.norm_of_nonneg hi.pos.le]
  exact hi.estimate _

lemma green_cost : Cost R false (fun i => green (P₁ i) (α i) (V₁ i)) :=
  operator_cost fun _ h => line.acts h

lemma inverse_cost : Cost R false (fun i => (shift (P₁ i) (α i) (V₁ i)).inverse) := by
  apply operator_cost
  intro W hW
  have hx := multiplier_cost line.pot line.level line.vec hW
  exact (hW.add ((line.acts hx).add (mult_cost (pair_right line.vec hx) line.vec))).congr
    (line.sep.mono fun _ hi => hi.inverse _)
end FamilyLine

end Corner.RankOne
