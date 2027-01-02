module
public import Resonant.Common.Potential

@[expose] public noncomputable section
namespace Corner.Common
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
open scoped ContDiff
open MeasureTheory TopologicalSpace Physical Outside Nonlinear Folds Reduce Crossing Away Isolate RankOne
open scoped RealInnerProductSpace
variable {N : ℕ} {d : Data N} {B : Base N} {x y z : E N} {D : Set (E N)} {U V : Family N}
  {v : Normal} {p u w : Field N} {i j k n M : ℕ} {a b c h r s t L A C θ K T β ε : ℝ}
  {ι κ : Type} {R : Regime ι} {H : ℕ → ℝ} {I : ℕ → ℕ} {σ : ι → ℝ} {flat : Bool}


variable {P Q Y W : ι → X B} {α β₀ ρ : ι → ℝ}

lemma align (hl : FamilyLine R P α Y ρ) (ha : Cost R true α) (hb : Cost R true β₀)
    (hd : Cost R true (fun i => Q i - P i))
    (hu : ∀ᶠ i in R.l, Fixed (Q i) (β₀ i) (W i) ∧ pair B (W i) (W i) = 1 ∧
      0 ≤ pair B (Y i) (W i)) :
    Cost R true (fun i => W i - Y i) := by
  have hq := hd.bounded.add hl.pot
  simp only [sub_add_cancel] at hq
  have hw := fixed_cost hq hb.bounded (hu.mono fun _ hi => ⟨hi.1,hi.2.1⟩)
  let E := fun i => β₀ i • W i - (Q i-P i)*W i
  have he : Cost R true E := (mult_cost hb hw).sub (hd.mul hw)
  have hf : ∀ᶠ i in R.l, Forced (P i) (W i) (E i) := by
    filter_upwards [hu] with i hi
    have h : Forced (Q i) (W i) (β₀ i • W i) := hi.1
    simpa only [E,← neg_sub (Q i) (P i),neg_mul,← sub_eq_add_neg] using h.change (P i)
  let e := fun i => α i • Y i
  have he' : Cost R true e := mult_cost ha hl.vec
  have hf' : ∀ᶠ i in R.l, Forced (P i) (Y i) (e i) := hl.sep.mono fun _ hi => hi.mode.fixed
  have hg := (he.sub (he'.smul (pair_right hl.vec hw))).clm (emb B)
  apply Forced.gain hl.pot (he.sub he') _ ((hf.and hf').mono fun _ h => h.1.sub h.2)
  apply Cost.of_le ((hg.smul hl.loss).smul (Cost.const R (2:ℝ)))
  filter_upwards [hl.sep,hu,hf,hf'] with i hl hu hf hf'
  rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2),
    norm_smul,Real.norm_of_nonneg hl.pos.le]
  exact (residual_near hl.mode.unit hu.2.1 hu.2.2).trans (mul_le_mul_of_nonneg_left
    (hl.bound _ _ (residual_orth hl.mode.unit _) (hf.sub (hf'.smul _))) (by norm_num))

end Corner.Common
