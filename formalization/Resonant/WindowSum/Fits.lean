module
public import Resonant.WindowSum.Center

@[expose] public noncomputable section
namespace Corner.WindowSum
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {v : Normal} {Y : Cylinder} {L : Levels} {ψ : Traveling}
    {N k n m j i M : ℕ} {a b c r s t C A B H p θ ε δ ρ η h x y D : ℝ}
    {d : Data N} {U : Family N} {f : Field N} {σ : Bool}
open Centers MeanWindow SingularPatch
open scoped ENNReal
open WindowGap
variable {ι X : Type} {I : Set ℝ} {V : ι → Set ℝ} {R : ℝ} {z : ℕ → ℕ → ℝ}

namespace Spot
variable (P : Spot v Y x y) (S : Scheme v Y L p)
include P

lemma high_index :
    ∀ᶠ R in 𝓝[>] (0:ℝ), High (height S x y R) (label Y x y R).1 := by
  let z := ratioAt v x y * x
  have hz : 0 < z := mul_pos (zero_lt_one.trans P.range.1) P.x_pos
  have hρ := P.rho
  have he : Tendsto (fun R => height S x y R * (label Y x y R).1) (𝓝[>] (0:ℝ)) (𝓝 (z / Y.ρ)) :=
    ((P.scaled_momentum S).div_const Y.ρ).congr fun R => by unfold meridianK; field_simp
  have h₀ := div_pos hz hρ
  filter_upwards [(P.to_zero S).eventually (Quartic.small_n _ (half_pos h₀)),
    he.eventually (lt_mem_nhds (half_lt_self h₀))] with R hl hh
  exact le_of_not_gt (fun hn => hh.not_gt (hl _ hn.le))

lemma opens :
    ∀ᶠ R in 𝓝[>] (0:ℝ), S.openAt (label Y x y R) := by
  filter_upwards [(P.to_zero S).mono_right nhdsWithin_le_nhds |>.eventually (gt_mem_nhds S.pos),
    P.high_index S,P.relative S zero_lt_one] with R hh hn hr
  exact ⟨⟨hr.1,hh⟩,P.allowed R,hn,hr.2.2⟩

lemma end_limit (b : ℝ) :
    Tendsto (fun R => timeH (height S x y R) (b * height S x y R ^ p) / R)
      (𝓝[>] (0:ℝ)) (𝓝 (ratioAt v x y)) := by
  have hp : 0 < p := lt_of_lt_of_le (by norm_num) S.power
  have he : Tendsto (fun R => height S x y R ^ p) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa [Real.zero_rpow hp.ne'] using
      ((P.to_zero S).mono_right nhdsWithin_le_nhds).rpow_const (.inr hp.le)
  have ht := (P.ratio_limit S).mul (he.const_mul b).rexp
  rw [mul_zero,Real.exp_zero,mul_one] at ht
  exact ht.congr fun R => by rw [timeH,div_mul_eq_mul_div]

lemma fits :
    ∀ᶠ R in 𝓝[>] (0:ℝ), region (height S x y R) p ⊆ Icc R (2*R) := by
  filter_upwards [eventually_mem_nhdsWithin,P.relative S zero_lt_one,
    (P.end_limit S (-1)).eventually (lt_mem_nhds P.range.1),
    (P.end_limit S 1).eventually (gt_mem_nhds P.range.2)] with R hR hh hl hu
  change 0 < R at hR
  rw [neg_one_mul,lt_div_iff₀ hR,one_mul] at hl
  rw [one_mul,div_lt_iff₀ hR] at hu
  rw [interval hh.1]
  exact Icc_subset_Icc hl.le hu.le

lemma usable :
    ∀ᶠ R in 𝓝[>] (0:ℝ), 0 < (label Y x y R).1 ∧ High (height S x y R) (label Y x y R).1 ∧
      meanLevel L (height S x y R) (label Y x y R).1 (label Y x y R).2 = 0 :=
  (P.first.eventually (eventually_gt_atTop 0)).and
    ((P.high_index S).and ((P.relative S zero_lt_one).mono fun _ h => h.2.2))

end Spot

end Corner.WindowSum
