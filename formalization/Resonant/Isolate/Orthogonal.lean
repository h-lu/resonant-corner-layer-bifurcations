module
public import Resonant.Isolate.Action

@[expose] public noncomputable section
namespace Corner.Isolate
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 320000
variable {N : ℕ} {d : Data N} {x y : E N} {r C h : ℝ}
open Physical Nonlinear Folds Reduce Crossing
variable {B : Base N} {f g φ ψ : Field N} {u v w p q : X B} {U F : Family N}
    {a b c k t ε : ℝ} {i j n : ℕ} {b₀ : Line} {V₀ : ℝ → X B}
open Away
variable {ι : Type} {R : Regime ι} {H : ℕ → ℝ} {τ : ι → ℝ} {L A₀ : ℝ}
   {I : ι → ℕ} {z z' f₀ g₀ : ι → X B} {α β : ι → ℝ}
variable {flat : Bool} {Y W : Type} [NormedAddCommGroup Y] [NormedAddCommGroup W]

lemma null_coeff (ht : At B U h) (hs : Simple (potential B U h) (reduced B U i h) v)
    (hw : pair B v w = 0) : ht.spectrum.coeff i w = 0 := by
  have he : Fixed (potential B U h) (reduced B U i h) (ht.spectrum.vec i) := by
    rw [ht.potential,reduced,ht.level,fixed_acts ht.pos]
    exact ht.spectrum.acts i
  rw [Resolution.coeff,hs.project he,map_smul,smul_apply,hw,smul_zero]

lemma orth_bound (ht : At B U h) (hs : Simple (potential B U h) (reduced B U i h) v)
    (hgap : ∀ j, j ≠ i → a ≤ |level B U j h|) (ha : 0 < a)
    (hw : pair B v w = 0) (he : Forced (potential B U h) w q) :
    a * ‖emb B w‖ ≤ h^2 * ‖emb B q‖ := by
  rw [ht.potential,acts_iff ht.pos] at he
  rw [← Real.norm_of_nonneg (sq_nonneg h),← norm_smul,← map_smul]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [mul_pow]
  refine hasSum_le (fun j => ?_) ((ht.spectrum.sum_sq w).mul_left (a^2))
    (ht.spectrum.sum_sq _)
  by_cases hj : j = i
  · subst j
    rw [null_coeff ht hs hw,zero_pow (by decide : 2 ≠ 0),mul_zero]
    exact sq_nonneg _
  rw [ht.spectrum.diagonal he,mul_pow]
  have hg := hgap _ hj
  rw [ht.level] at hg
  exact mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ ha.le hg 2).trans_eq (sq_abs _))
    (sq_nonneg _)

lemma orth_gain (hs : Interval B U ε) (he : 0 < ε) (hw : Weights B.d U)
    (hf : Cost R flat f₀)
    (hc : ∀ᶠ i in R.l, Center B U (R.h i) (I i) L A₀ (z i))
    (ho : ∀ᶠ i in R.l, pair B (z i) (z' i) = 0 ∧
      Forced (potential B U (R.h i)) (z' i) (f₀ i)) :
    Cost R flat z' := by
  refine Forced.gain (pot_cost hs he hw R) hf ?_ (ho.mono fun _ hi => hi.2)
  apply Cost.of_le (((hf.clm (emb B)).smul (mul_time R)).smul (Cost.power R (-L)))
  filter_upwards [hc,ho,R.pos] with i hi h₁ hp
  rw [norm_smul,norm_smul,Real.norm_of_nonneg (Real.rpow_nonneg hp.le _),
    Real.norm_of_nonneg (sq_nonneg _),Real.rpow_neg hp.le,
    le_inv_mul_iff₀ (Real.rpow_pos_of_pos hp _)]
  exact orth_bound hi.reg hi.mode hi.gap (Real.rpow_pos_of_pos hp _) h₁.1 h₁.2

def residualPart (v w : X B) := w - pair B v w • v

lemma residual_orth (hv : pair B v v = 1) (w : X B) :
    pair B v (residualPart v w) = 0 := by
  rw [residualPart,map_sub,map_smul,smul_eq_mul,hv,mul_one,sub_self]

lemma residual_near (hv : pair B v v = 1) (hw : pair B w w = 1)
    (hp : 0 ≤ pair B v w) :
    ‖emb B (w-v)‖ ≤ 2*‖emb B (residualPart v w)‖ := by
  have hh := abs_norm_sub_norm_le (emb B w) (emb B (pair B v w • v))
  rw [← map_sub,pair_one hw,map_smul,norm_smul,Real.norm_of_nonneg hp,pair_one hv,
    mul_one] at hh
  rw [show w-v = residualPart v w - (1-pair B v w) • v by
    rw [residualPart,sub_smul,one_smul]; abel,map_sub,map_smul,two_mul]
  refine (norm_sub_le ..).trans (add_le_add le_rfl ?_)
  rwa [norm_smul,Real.norm_eq_abs,pair_one hv,mul_one]

end Corner.Isolate
