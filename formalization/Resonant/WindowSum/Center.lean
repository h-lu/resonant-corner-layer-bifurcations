module
public import Resonant.WindowSum.Scale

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

def height (S : Scheme v Y L p) (x y R : ℝ) :=
  S.z (label Y x y R).1 (label Y x y R).2

def approx (v : Normal) (Y : Cylinder) (x y R : ℝ) :=
  reference v.a Y.ρ (label Y x y R).1 (label Y x y R).2

namespace Spot
variable (P : Spot v Y x y) (S : Scheme v Y L p)
include P

lemma relative (hδ : 0 < δ) :
    ∀ᶠ R in 𝓝[>] (0:ℝ), 0 < height S x y R ∧
      |height S x y R / approx v Y x y R - 1| ≤ δ ∧
      meanLevel L (height S x y R) (label Y x y R).1 (label Y x y R).2 = 0 := by
  obtain ⟨j,hj⟩ := S.center δ hδ
  filter_upwards [P.first.eventually (eventually_ge_atTop j),
    P.first.eventually (eventually_gt_atTop 0)] with R hn hn'
  exact hj _ _ (hn.trans (Nat.le_add_right _ _)) (P.allowed R) hn'

lemma ratio_limit :
    Tendsto (fun R => height S x y R / R) (𝓝[>] (0:ℝ)) (𝓝 (ratioAt v x y)) := by
  have he : Tendsto (fun R => height S x y R / approx v Y x y R)
      (𝓝[>] (0:ℝ)) (𝓝 1) := by
    refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
    filter_upwards [P.relative S (half_pos hδ)] with R hh
    rw [Real.dist_eq]
    exact hh.2.1.trans_lt (half_lt_self hδ)
  have hap : Tendsto (fun R => approx v Y x y R / R) (𝓝[>] (0:ℝ)) (𝓝 (ratioAt v x y)) := by
    unfold approx reference ratioAt
    refine (tendsto_const_nhds.div P.frequency (radial P.x_pos).ne').congr
      (fun R => ?_)
    rw [Pi.div_apply,mul_comm R,div_mul_eq_div_div]
  have hl : 0 < ratioAt v x y := zero_lt_one.trans P.range.1
  have hm := he.mul hap
  rw [one_mul] at hm
  apply hm.congr'
  filter_upwards [hap.eventually (lt_mem_nhds hl)] with R hh
  have hn : approx v Y x y R ≠ 0 := by intro h; simp [h] at hh
  rw [div_mul_div_cancel₀ hn]

lemma to_zero :
    Tendsto (height S x y) (𝓝[>] (0:ℝ)) (𝓝[>] 0) := by
  have hm := (P.ratio_limit S).mul Azimuth.small
  rw [mul_zero] at hm
  refine tendsto_nhdsWithin_iff.mpr ⟨hm.congr' ?_,(P.relative S zero_lt_one).mono fun _ h => h.1⟩
  filter_upwards [eventually_mem_nhdsWithin] with R hR
  exact div_mul_cancel₀ _ (ne_of_gt hR)

lemma scaled_momentum :
    Tendsto (fun R => meridianK Y (height S x y R) (label Y x y R).1)
      (𝓝[>] (0:ℝ)) (𝓝 (ratioAt v x y * x)) := by
  apply ((P.ratio_limit S).mul P.momentum).congr'
  filter_upwards [eventually_mem_nhdsWithin] with R hR
  change 0 < R at hR
  unfold meridianK
  field_simp

end Spot

end Corner.WindowSum
